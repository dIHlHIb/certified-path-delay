# Certified first-passage delay in coupled CMOS paths

How long can a signal take to pass through eight logic gates when each transistor switches at a slightly different voltage? Use these examples to check a timing tool's predictions for the **first** time the output reaches half the supply voltage. Start with a simple chain of inverters. Then try a model that tracks charge inside the gates. Both are research examples.

**Version 2** · [Paper](paper.pdf) · [LaTeX source](paper.tex) · [Replay](verify.py)

## Partial Lean 4.19.0 proof

Run the independent Lean replay with `LEAN=/path/to/lean sh check.sh`. It uses Python 3.9+ with `lzma` and `cc`, works offline and needs no mathlib. [Proof status and trust](STATUS.md) lists the theorems, assumptions, all 19 uses of `native_decide` and four mutations that must fail.

Lean checks the integer barrier and crossing tests for twelve square-law and six smooth certificates. It proves a confinement lemma for abstract face slacks under local sign and compactness hypotheses. The delay proofs assume that a trace stays inside each archived slab at its recorded step given an enclosed start and strictly positive computed margins. They derive the reported intervals, five-cell coverage and conditional corner comparisons. With the stated witness, scale and extrema hypotheses they also derive bounds on the supremum, infimum, spread and cross-multiplied width ratios.

Lean [constructs a trace satisfying the model hypotheses for each of the eighteen cases](lean/Witnesses.lean), but this does not show that any such trace solves the circuit equations.

**Applying these bounds to the physical trajectories remains conditional.** For a physical delay require ordered ticks bracketing the same continuous first touch. The square `Models` premise alone permits a negative upper tick because its crossing rule only bounds that tick from above. The paper supplies the circuit interpretation. The assumptions include the local contact estimates, joined observations, initial state, first-touch interpretation and correct correspondence of each trace to fixed parameters. The analytic device estimates, existence and continuation of solutions and correctness of the original programs remain outside Lean.

The external replay driver pairs archive headers and controls with cases and units. The checks rely on 19 uses of native evaluation and the corresponding compiler and runtime. Floating exponential and logarithm evaluations propose charge brackets. Integer residual, interpolation and tail checks justify them.

## What was known

[Horowitz](https://www-vlsi.stanford.edu/people/alum/pdf/8401_Horowitz_TimingModels.pdf) studied nonlinear MOS waveform bounds. [COHO](https://www.cecs.uci.edu/~papers/aspdac08/pdf/p410_5A-3.pdf) propagates faces of projected sets. [Differential inequalities](https://doi.org/10.1007/s10898-014-0235-6) and [auxiliary-variable interval refinement](https://arxiv.org/abs/2509.19472) give continuous enclosures. [SRAM verification](https://mason.gmu.edu/~spudukot/Files/TCAD14.pdf) already uses reachability under threshold variation.

We found no prior proof of these specific bounds. The contribution is the choice of adjacent voltage combinations, the certified examples and a counterexample to reusing a particular pair of corners. The moving-face test builds on established methods. We make no general priority or speed claim.

## Reproduce all bounds

From this directory, run

```sh
python3 -B verify.py
```

Use Python 3.9+ with standard-library `lzma` and a C++17 compiler supporting signed `__int128` and `-ftrapv`. Tested with Clang. The driver uses `c++` by default. Set `CXX` to an executable path if necessary. The check runs offline, builds temporary executables and processes the files sequentially. A test run took about 95 seconds including compilation. To build the paper with T1 encoding and Latin Modern fonts, run `pdflatex -interaction=nonstopmode -no-shell-escape paper.tex` twice in a scratch directory containing the source.

| Eight stages | Offsets | All delays (ps) | Worst delay (ps) | Spread at least (ps) | Width / spread |
|---|---:|---:|---:|---:|---:|
| Square law, 0.10 fF links | 16 | [38.900, 49.2625] | [47.71, 49.2625] | 8.150 | ≤ 829/652 < 1.272 |
| Square law, 0.18 fF links | 16 | [41.200, 58.550] | [51.93, 58.550] | 9.000 | ≤ 347/180 < 1.928 |
| EKV-based inverters | 16 | [48.56, 65.88] | [60.760, 65.88] | 9.965 | ≤ 3464/1993 < 1.739 |
| EKV-based mixed path | 20 | [48.09, 68.71] | [61.43, 68.71] | 9.690 | ≤ 2062/969 < 2.128 |

The 1 V input rises linearly in 10 ps and holds. The initial outputs alternate high and low, starting high. Delay is the first time output eight reaches 0.5 V, minus 5 ps for the input midpoint. A touch counts even if the output immediately retreats. Each threshold magnitude varies independently in [0.32, 0.38] V and stays fixed. Worst means supremum. Spread means supremum minus infimum over the same parameter box. Subtract the **upper** end of a fast point's interval from the **lower** end of a slow point's interval to prove a lower bound on spread. Divide the all-delay width by that lower bound. Neither point has to be optimal.

To test a prediction, compare it with the intervals below for known threshold choices (witnesses). Missing a whole witness interval rules the prediction out. Covering the entire all-delay interval guarantees coverage. A narrower prediction may still be valid because the proved outer bounds can be loose.

### 1. Square-law chain

Each output has **1 fF total** diagonal capacitance including its links. The [square-law data](square/delays.txt) retain the two link values and twelve certificates from the first version. The [new checker](square/check.cpp) uses integer determinants, considers every active set of the four squared terms outside the rails and controls interpolation error on quadratic barriers.

The driver is the transistor that pulls toward the new logic level. The opponent pulls toward the old one. At zero coupling a low driver threshold and high opposing threshold at every stage minimize delay. Reversing these choices maximizes delay. At 0.10 fF the two corners give [39.650, 39.700] and [47.525, 47.575] ps. All thresholds low give [39.54, 39.56] ps and all high give [47.71, 47.72] ps, strictly beating both. The spread is at least 47.71 − 39.56 = 8.15 ps.

At 0.18 fF the all-low and all-high points give [42.92, 42.93] and [51.93, 51.95] ps. The same subtraction gives 51.93 − 42.93 = 9.00 ps. The overall interval encloses the results for five closed cells that together cover all threshold choices. A single cell covers each chosen vector for the whole run.

### 2. EKV-based paths

Each output has **1 fF external** capacitance plus device charges. The current uses [Enz, sections 5.5.2 and 5.5.3.3](https://www.ekvmodel.com/book/05.The%20Short-channel%20MOSFET%20Model/Short_channel_MOSFET_model.html) with drain-induced barrier lowering (DIBL). The drain and source partition adapts [Brinson, p. 10, equations 6–9 and 14–15](https://qucs.github.io/docs/report/EKV26.pdf#page=11). The balancing gate, zero intrinsic bulk charge, junctions, overlaps and numerical parameters are specified in the paper.

The mixed path is inverter, NAND2, NOR2, then five inverters. The second input is tied high for NAND and low for NOR. Both series networks release during the transition. Each internal node starts at its rail and has a 0.25 fF shunt plus both incident diffusion charges. The [integer checker](smooth/check.cpp) includes both internal states, the prescribed input column and both orientations of each coupling. It proves nonsingularity on each entire slab before testing its faces. Library exponential and logarithm calls only propose charge brackets. Integer logarithm bounds certify the brackets, with explicit interpolation and tail bounds.

The [six intervals](smooth/delays.txt) include the two full boxes and four feasible vectors. For the inverters the two witness intervals are [50.670, 50.795] and [60.760, 60.890] ps. For the mixed path they are [51.18, 51.74] and [61.43, 62.04] ps. The respective spread bounds are 60.760 − 50.795 = 9.965 ps and 61.43 − 51.74 = 9.69 ps.

In the smooth checker's masks, `-` means 0.32 V, `+` means 0.38 V and `*` means the closed range. Order within a stage is switched driver, switched opponent, then tied series and tied parallel if present.

## Reading and testing the certificates

The [proof](paper.pdf) uses moving upper and lower bounds on voltages and on weighted sums of neighboring voltages. At every boundary the circuit must move strictly inward relative to the boundary. At the ramp corner and all other joins, each time interval uses its own one-sided slopes. The upper bound rules out even a touch before the reported start time. A lower endpoint above half supply forces a hit by the reported end time.

The eighteen XZ files expand to ASCII. Rows are consecutive steps. Voltage controls are in units of 10⁻¹² V. The initial progress coordinates are zero, with odd output voltages and the NOR internal voltage reflected about half supply. Each step reuses the previous endpoints exactly. The programs fix the cases and mesh lengths independently of the proposed bounds, check each step, derive the first-passage indices and compare them with the tables.

* [Square data](square/data/) use a header with link percent, observation set, steps per ps and a label. `V` uses voltages, `P` appends eight adjacent pairs. `box` leaves all thresholds free. For points, symbols are the signs of (0.35 − driver threshold) and (opponent threshold − 0.35). In split cells `h` means [0.32, 0.35] and `l` means [0.35, 0.38], with `*` free. These older labels differ from the smooth masks. Five running sums with zero initial histories recover each column from fifth backward differences. Each observation gives lower middle and end, then upper middle and end controls.
* [Smooth data](smooth/data/) have no header. Each row gives lower and upper ends of linear bounds for eight outputs, then any internal nodes in stage order, then eight strips. The mesh uses 100 steps/ps except for the two inverter point runs at 200. The original proposals used five floating slope updates per step. Acceptance depends solely on the checked inequalities.
* The replay checks 41,029 square and 51,174 smooth steps. It also rejects changed first-step controls. [Additional tests](model_test.cpp) exercise invalid domains and a failed pivot, check non-reciprocity and compare the smooth stamps against physical currents and numerical differences of terminal charges. Agreement at sampled points is only a diagnostic.

For the optional search, compile `c++ -O3 -std=c++17 search.cpp -o search` and run `./search`. The [simulator](search.cpp) advances physical charges by explicit midpoint integration and iterates to recover node voltages. It found no escape in 4,172 trials, including interior vectors, corners, single-coordinate flips and local perturbations. Trials can repeat and sampled trajectories can miss early touches.

## Limits

The corner failure concerns only the specified pair at 0.10 fF. At positive coupling we do not prove any witness optimal or require a unique crossing. The smooth benchmark omits velocity saturation, channel length modulation, mobility degradation, gate leakage and dynamic channel transport. It is a selected combination of equations without a complete EKV implementation or calibration. No guarantee extends to a different stimulus, load, gate mix, time-varying threshold, commercial corner policy or fabricated circuit.

> The following original scope statement describes the paper and its C++ replay. The separate Lean development above was added later.

The theorem applies to other current and charge laws if the node equations are complete, charges are continuously differentiable, currents and charge derivatives are locally Lipschitz in the voltages, and the remaining conditions on page 3 hold. Each time interval needs an invertible matrix of charge derivatives over the entire voltage box. The code verifies the finite inequalities for these paths only. The paper specifies the wiring and gives the mathematical arguments for regularity, the arithmetic bounds and confinement. The compiler, arithmetic implementation and runtime remain trusted. The original paper and the C++ programs were not verified in a proof assistant. The later, partial Lean verification is described in STATUS.md.

## Review and reuse

AI systems wrote the proofs, programs and text. Independent AI reviews re-derived the main proof steps for both models. One produced the integer checkers and a separate physical-charge simulator. A further review tested the derivations on small cases with separate programs. No human or journal has reviewed this work.

The checkers share some mathematical choices with the proposal procedure, including elimination order and gate subdivision. The earlier square-law version also underwent two independent AI reviews.

By dIHlHIb. [MIT for code and certificate data, CC BY 4.0 for text](LICENSE). See [CITATION.cff](CITATION.cff).

