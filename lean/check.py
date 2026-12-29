"""Offline Lean 4.19.0 replay. Run with sh check.sh."""
import math
import os
import re
import shutil
import subprocess
import tempfile
import lzma
from pathlib import Path

root = Path(__file__).resolve().parent
lean = shutil.which(os.environ.get("LEAN", "lean"))
if not lean:
    raise SystemExit("Set LEAN to the executable for Lean 4.19.0")
lean = os.path.abspath(lean)
allowed = {"propext", "Classical.choice", "Quot.sound"}
native = set("""
Delay.Eight.fine_table Delay.Eight.fine_delay Delay.Eight.fast_table Delay.Eight.fast_delay
Delay.Eight.slow_table Delay.Eight.slow_delay Delay.Eight.naiveF_table
Delay.Eight.naiveF_delay Delay.Eight.naiveS_table Delay.Eight.naiveS_delay
Delay.Eight.stressF_table Delay.Eight.stressF_delay Delay.Eight.stressS_table
Delay.Eight.stressS_delay Delay.Eight.cell1_table Delay.Eight.cell1_delay
Delay.Eight.cell2_table Delay.Eight.cell2_delay Delay.Eight.cell3_table
Delay.Eight.cell3_delay Delay.Eight.cell4_table Delay.Eight.cell4_delay
Delay.Eight.cell5_table Delay.Eight.cell5_delay Delay.Eight.all18 Delay.Eight.beaten
Delay.Eight.spread10 Delay.Eight.spread18
Delay.Eight.wholeBox Delay.square10 Delay.square18 Delay.inverters Delay.mixed Delay.Smooth.brackets
""".split())
ban = (r"\b(sorry|sorryAx|admit|axiom|unsafe|implemented_by|extern|opaque|partial|"
       r"notation|infix[lr]?|postfix|prefix|syntax|macro|macro_rules|elab|"
       r"elab_rules|run_tac|run_cmd|ofReduceBool|ofReduceNat|csimp)\b")
smooth = ("box", "long", "fast", "slow", "longfast", "longslow")
for case in smooth:
    native.update(f"Delay.Smooth.{case}_{kind}" for kind in ("table", "delay"))
native.update({n.removesuffix("_table") + "_witness" for n in native if n.endswith("_table")})
order = ["Certificate", "Fixed", "Rows", "Matrices", "Cases", "Consequences", "Interface", "Charge", "Arithmetic", "Smooth",
         "Witness", "Faces", "Bounds", "Cells", "Paths", "Mutations",
         *["Run"+case.capitalize() for case in smooth], "Results", "Witnesses"]
compiled = {"Certificate", "Fixed", "Charge", "Smooth"}

# The square files hold one header line and the controls. Lean receives the
# controls only, so the header is compared with the case it must describe.
headers = {"fine": "10 P 80 box", "fast": "10 V 100 " + "+-"*8, "slow": "10 V 100 " + "-+"*8,
           "naiveF": "10 V 40 " + "+"*16, "naiveS": "10 V 40 " + "-"*16,
           "stressF": "18 V 100 " + "+-"*8, "stressS": "18 V 100 " + "-+"*8,
           "cell1": "18 P 40 " + "h*h*".ljust(16, "*"), "cell2": "18 P 40 " + "h*l*".ljust(16, "*"),
           "cell3": "18 P 40 " + "l*h*".ljust(16, "*"), "cell4": "18 P 40 " + "l*l*h*".ljust(16, "*"),
           "cell5": "18 P 40 " + "l*l*l*".ljust(16, "*")}


def propose(target):
    # Untrusted approximations. Charge.lean checks both residuals.
    with target.open("w", encoding="ascii") as f:
        for i in range(-20000, 40001):
            v = 40*i/20000
            z = v if v < 0 else math.log1p(v/2)
            for _ in range(12):
                w = 2*math.exp(z)
                z -= (z+w-v)/(1+w)
            print(int(math.exp(z)*10**14), file=f)


def running():
    stop = os.environ.get("REPLAY_STOP_FILE")
    if stop and Path(stop).exists():
        raise SystemExit("Stopped before next operation")


def supply(target):
    for kind, names, count in (("square", headers, 41029), ("smooth", smooth, 51174)):
        folder = root.parent / kind
        table = [r.split() for r in (folder / "delays.txt").read_text().splitlines()[1:]]
        if sorted(r[0] for r in table) != sorted(names):
            raise SystemExit("Unexpected cases in " + kind)
        steps = 0
        for name, lo, hi in table:
            running()
            sq = kind == "square"
            module = "Cases" if sq else "Run"+name.capitalize()
            src = (root / (module+".lean")).read_text()
            if not all(re.fullmatch(r"\d+\.\d{4}", s) for s in (lo, hi)):
                raise SystemExit("Delay units")
            ticks = " ".join(str(int(s.replace(".", ""))) for s in (lo, hi))
            if f"theorem {name}_table : check {name} {ticks} " not in src:
                raise SystemExit(f"{kind}/{name} differs from delays.txt")
            with lzma.open(folder / "data" / (name+".xz"), "rt", encoding="ascii") as f:
                if sq and f.readline().rstrip("\n") != headers[name]:
                    raise SystemExit("Header of " + name)
                rows = f.read()
            steps += len(rows.splitlines())
            (target / (("" if sq else "ekv_")+name+".txt")).write_text(rows, encoding="ascii")
            if name in ("fine", "box", "long"):
                (target / (name+".row")).write_text(rows.partition("\n")[0], encoding="ascii")
        if steps != count:
            raise SystemExit("Unexpected step count in " + kind)
        print(kind, steps, "steps", flush=True)
    propose(target / "knots.txt")


def check(top):
    running()
    version = subprocess.check_output([lean, "--version"], text=True)
    if "version 4.19.0," not in version:
        raise SystemExit("Use Lean 4.19.0")
    print(version.strip(), flush=True)
    home = subprocess.check_output([lean, "--print-prefix"], text=True).strip()
    work = top / "lean"
    work.mkdir()
    (top / "data").mkdir()
    supply(top / "data")
    env = dict(os.environ, LEAN_PATH=str(work), LEAN_NUM_THREADS="1")
    if sorted(order) != sorted(p.stem for p in root.glob("*.lean")):
        raise SystemExit("Unexpected list of Lean files")
    seen, reports, plugin = set(), [], []
    sites = set()
    for mod in order:
        running()
        src = (root / (mod + ".lean")).read_text()
        code = re.sub(r"--[^\n]*", " ", re.sub(r"/-.*?-/", " ", src, flags=re.S))
        hit = re.search(ban, code.replace("#print axioms", ""))
        if hit:
            raise SystemExit(f"Unexpected source in {mod}: {hit.group()}")
        names = re.findall(r"^theorem (\w+) .*:= by native_decide$", code, re.M)
        if len(names) != code.count("native_decide"):
            raise SystemExit("Unlisted native proof in " + mod)
        ns = "Eight" if mod == "Cases" else "Smooth"
        sites.update(f"Delay.{ns}.{s}" for s in names)
        (work / (mod + ".lean")).write_text(src)
        print("Checking", mod, flush=True)
        extra = ["-c", mod+".c"] if mod in compiled else []
        result = subprocess.run([lean, "-j1", "-DwarningAsError=true", *plugin, *extra,
                                 "-o", mod+".olean", "--root="+str(work), str(work / (mod+".lean"))], cwd=work, env=env, text=True,
                                stdout=subprocess.PIPE, stderr=subprocess.STDOUT)
        print(result.stdout, end="", flush=True)
        if result.returncode or "sorry" in result.stdout:
            raise SystemExit("Check failed in " + mod)
        if mod == "Mutations":
            expected = "some [true, false, true, false, false, true, false]"
            if result.stdout.strip() != expected:
                raise SystemExit("Unexpected mutation or control result")
            print("Four changed faces rejected, three original rows accepted.", flush=True)
        lines = [s for s in result.stdout.splitlines()
                 if "depends on axioms:" in s or "does not depend on any axioms" in s]
        if len(lines) != len(re.findall(r"^#print axioms ", src, re.M)):
            raise SystemExit("Missing axiom report in " + mod)
        for line in lines:
            deps = set(re.findall(r"[\w.]+", line.partition("depends on axioms:")[2]))
            if "Lean.ofReduceBool" in deps:
                seen.add(line.split("'")[1])
                deps.remove("Lean.ofReduceBool")
            if deps - allowed:
                raise SystemExit("Unexpected axiom in " + line)
        reports.extend(lines)
        if mod in compiled:
            running()
            flags = ["-undefined", "dynamic_lookup"] if os.uname().sysname == "Darwin" else []
            subprocess.run(["cc", "-O1", "-fPIC", "-shared", *flags, "-I", home+"/include",
                            mod+".c", "-o", mod+".so"], cwd=work, check=True)
            plugin.append("--plugin=" + str(work / (mod+".so")))
    if sites != {n for n in native if n.endswith(("_table", ".brackets"))}:
        raise SystemExit("Unexpected native proof sites")
    if seen != native:
        raise SystemExit("Unexpected native proof dependencies")
    if "\n".join(reports) + "\n" != (root / "AXIOMS.txt").read_text():
        raise SystemExit("Axiom report differs from AXIOMS.txt")
    print("Lean checks passed.")


if __name__ == "__main__":
    directory = Path(tempfile.mkdtemp()).resolve()
    try:
        check(directory)
    finally:
        # Only the files in these two flat build directories belong to replay.
        for folder in (directory / "lean", directory / "data"):
            if folder.exists():
                for file in folder.iterdir():
                    file.unlink()
                folder.rmdir()
        directory.rmdir()
