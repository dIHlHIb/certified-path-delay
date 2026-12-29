import Charge
namespace Delay.Smooth

structure Case where
  n : Nat
  m : Int
  mask : String

def thresholds (p : Case) : Option (Array R) := do
  guard ((p.n == 8 || p.n == 10) && p.mask.length == 2*p.n)
  guard (p.m > 0 && U % (10*p.m) == 0)
  let mut a := #[]
  for c in p.mask.toList do
    guard (c == '+' || c == '-' || c == '*')
    a := a.push ((if c == '+' then 38 else 32)*(U/100),
                 (if c == '-' then 32 else 38)*(U/100))
  return a

-- Node n is the prescribed input. Node n+1 is a constant tie.
abbrev Vec := Array R
structure Stamp where
  row : Nat
  col : Nat
  val : R
  deriving Inhabited
structure Branch where
  src : Nat
  sink : Nat
  val : R
  deriving Inhabited
structure Stage where
  entries : Array Stamp
  currents : Array Branch
  deriving Inhabited

def stamp (tab : Grid) (n : Nat) (out : Array Stamp) (d s g : Nat)
    (gate drain source t : R) : Option (Array Stamp) := do
  let mat ← jac tab gate drain source t
  let id := #[d,s,g]
  let mut a := out
  for i in [:3] do
    if id[i]! < n then
      for j in [:3] do
        if id[j]! ≤ n then
          let x := mat[3*i+j]!
          let v := if (i == 2) == (j == 2) then x else neg x
          a := a.push ⟨id[i]!,id[j]!,v⟩
  return a

def tile (y : R) (j parts : Nat) : R :=
  let v := fun (i : Nat) => y.1+(y.2-y.1)*i/parts
  (v j,v (j+1))

def outside (x : R) := x.2 < 0 || x.1 > U
def gain (i : Nat) : Int := if i%2 == 0 then 56 else 42
def predNode (n i : Nat) := if i == 0 then n else i-1
def stack (n i : Nat) := n == 10 && (i == 1 || i == 2)
def base (n i : Nat) :=
  2*i + (if n == 8 || i < 2 then 0 else if i == 2 then 2 else 4)

def stage (tab : Grid) (n : Nat) (t v : Vec) (i : Nat) : Option Stage := do
  let g := predNode n i
  let tie := n+1
  let z := if stack n i then i+7 else tie
  let x := v[i]!
  let y := v[g]!
  let a := if z == tie then zero else v[z]!
  let kd := gain i
  let ko := 98-kd
  let j := base n i
  let d := sub one x
  let e ← stamp tab n #[] i tie g y d zero t[j]!
  let e ← stamp tab n e i z g (sub one y) x a t[j+1]!
  if z == tie then
    let parts := if outside x then 16 else 1
    let mut net := zero
    for k in [:parts] do
      let u := tile y k parts
      let first ← channel tab u d zero t[j]! kd
      let second ← channel tab (sub one u) x zero t[j+1]! ko
      let f := sub first second
      net := if k == 0 then f else hull net f
    return ⟨e,#[⟨i,tie,net⟩]⟩
  else
    let e ← stamp tab n e z tie tie one a zero t[j+2]!
    let e ← stamp tab n e i tie tie zero d zero t[j+3]!
    let p ← channel tab y d zero t[j]! kd
    let q ← channel tab zero d zero t[j+3]! kd
    let r ← channel tab (sub one y) x a t[j+1]! ko
    let s ← channel tab one a zero t[j+2]! ko
    return ⟨e,#[⟨i,tie,add p q⟩,⟨z,i,r⟩,⟨z,tie,neg s⟩]⟩

structure System where
  c : Vec
  f : Vec
  terms : Array Branch
  stages : Array Stage

def assemble (tab : Grid) (n : Nat) (t v : Vec) (old : Vec) (cache : Array Stage) :
    Option System := do
  let mut c := Array.replicate (n*(n+1)) zero
  let mut f := Array.replicate n zero
  let mut terms := #[]
  let mut stages := #[]
  for i in [:n] do
    c := c.set! (i*(n+2)) (if i < 8 then one else pin (U/4))
  for i in [:8] do
    let same := fun j => v[j]! == old[j]!
    let reuse := cache.size == 8 && same i && same (predNode n i) &&
      (!stack n i || same (i+7))
    let block ← if reuse then some cache[i]! else stage tab n t v i
    stages := stages.push block
    for a in block.entries do
      let j := a.row*(n+1)+a.col
      c := c.set! j (add c[j]! a.val)
    for b in block.currents do
      terms := terms.push b
      f := f.set! b.src (add f[b.src]! b.val)
      if b.sink < n then f := f.set! b.sink (sub f[b.sink]! b.val)
  return ⟨c,f,terms,stages⟩

def W := pin (7*(U/100))

-- Back substitution for the eight-state tridiagonal path.
def chain (a : System) (du : R) (target : Nat) (strip : Bool) : Option R := do
  let mut l := Array.replicate 8 zero
  let mut r := Array.replicate 8 zero
  for k in [:8] do
    let i := 7-k
    let mut d := a.c[i*9+i]!
    let mut b := a.f[i]!
    if i < 7 then
      let u := a.c[i*9+i+1]!
      d := sub d (mul u l[i+1]!)
      b := sub b (mul u r[i+1]!)
    guard (d.1 > 0)
    l := l.set! i (ratio a.c[i*9+predNode 8 i]! d)
    r := r.set! i (ratio b d)
  let mut y := du
  for i in [:target] do y := sub r[i]! (mul l[i]! y)
  return add r[target]! (mul (sub (if strip then W else zero) l[target]!) y)

-- Descending Gauss-Jordan on ten states. At pivot k only columns
-- below k of M and columns k through 9 of the pivot's identity row matter.
def inverse (a : System) : Option Vec := do
  let mut c := a.c
  let mut e := Array.replicate 100 zero
  for h in [:10] do
    let k := 9-h
    let d := c[11*k+k]!
    guard (d.1 > 0)
    e := e.set! (10*k+k) one
    for j in [:k] do
      let z := 11*k+j
      if c[z]! != zero then c := c.set! z (ratio c[z]! d)
    for j in [k:10] do
      let z := 10*k+j
      if e[z]! != zero then e := e.set! z (ratio e[z]! d)
    for i in [:10] do
      let b := c[11*i+k]!
      if i != k && b != zero then
        for j in [:k] do
          let p := c[11*k+j]!
          let z := 11*i+j
          if p != zero then c := c.set! z (sub c[z]! (mul b p))
        for j in [k:10] do
          let p := e[10*k+j]!
          let z := 10*i+j
          if p != zero then e := e.set! z (sub e[z]! (mul b p))
  return e

def weighted (w : Vec) (b : Branch) : R :=
  sub w[b.src]! (if b.sink ≥ 10 then zero else w[b.sink]!)

def mixedRate (tab : Grid) (t v : Vec) (a : System) (du : R)
    (i : Nat) (strip : Bool) : Option R := do
  let e ← inverse a
  let mut w := #[]
  let mut feed := if strip && i == 0 then W else zero
  for j in [:10] do
    let z := if strip && i > 0 then mul W e[10*(i-1)+j]! else zero
    let weight := add e[10*i+j]! z
    w := w.push weight
    feed := sub feed (mul weight a.c[11*j+10]!)
  let splitGate := stack 10 i && outside v[i]!
  let idx := if i == 1 then 1 else 4
  let mut f := mul feed du
  for j in [:a.terms.size] do
    if !(splitGate && (j == idx || j == idx+1)) then
      let term := a.terms[j]!
      f := add f (mul (weighted w term) term.val)
  if splitGate then
    let x := v[i]!
    let d := sub one x
    let j := base 10 i
    let kd := gain i
    let tied ← channel tab zero d zero t[j+3]! kd
    let wa := weighted w a.terms[idx]!
    let wb := weighted w a.terms[idx+1]!
    let mut span := zero
    for k in [:16] do
      let u := tile v[i-1]! k 16
      let first ← channel tab u d zero t[j]! kd
      let second ← channel tab (sub one u) x v[7+i]! t[j+1]! (98-kd)
      let part := add (mul wa (add first tied)) (mul wb second)
      span := if k == 0 then part else hull span part
    f := add f span
  return f


def selectEnd (upper : Bool) (a : R) : Int := if upper then a.2 else a.1

-- Work in [nodes, prescribed input, strips] order on each face.
def face (tab : Grid) (n : Nat) (m : Int) (t start stop v : Vec)
    (du : R) (cache : Array Stage) (j : Nat) (upper : Bool) : Option Edge := do
  let strip := decide (j ≥ n)
  let i := if strip then j-n else j
  let g := predNode n i
  let y := n+1+i
  let side := selectEnd upper
  let mut b := v
  if !strip then
    b := b.set! i (hull (pin (side start[i]!)) (pin (side stop[i]!)))
  if i < 8 then
    let project := fun (a : Vec) =>
      if strip then sub (pin (side a[y]!)) (mul W (pin (side a[g]!)))
      else ratio (pin (side a[y]!-side a[i]!)) W
    let r := hull (project start) (project stop)
    let z := if strip then i else g
    let old := b[z]!
    let bound := if strip == upper then (max old.1 r.1,old.2) else (old.1,min old.2 r.2)
    -- A disjoint intersection makes this face vacuous.
    if bound.1 > bound.2 then return (1,1)
    b := b.set! z bound
  let a ← assemble tab n t b v cache
  let rate ← if n == 8 then chain a du i strip else mixedRate tab t b a du i strip
  let idx := if strip then y else i
  let slope := (side stop[idx]!-side start[idx]!)*m
  let slack := if upper then slope-rate.2 else rate.1-slope
  return (slack,slack)

def linear (a : Curve) : Bool := 2*a.b == a.a+a.c && -2*U ≤ a.c && a.c ≤ 2*U

def slab (p : Case) (tab : Grid) : Margins :=
  let params := thresholds p
  fun k b => do
    let t ← params
    let n := p.n
    guard (tab.size == 60001 && b.size == n+8 && b.all fun z => linear z.lo && linear z.hi)
    let join := fun (a : Vec) (j : Nat) =>
      a.extract 0 n ++ #[pin (min U (j*(U/(10*p.m))))] ++ a.extract n (n+8)
    let start := join (starts b) k
    let stop := join (ends b) (k+1)
    let v := (Array.range (n+1)).map fun i => hull start[i]! stop[i]!
    let du := pin ((stop[n]!.1-start[n]!.1)*p.m)
    let full ← assemble tab n t v #[] #[]
    -- Require a successful full-box elimination independently of all faces.
    if n == 8 then
      let _ ← chain full du 7 false
    else
      let _ ← inverse full
    let mut es := []
    for j in [:n+8] do
      for upper in [false,true] do
        let margin ← face tab n p.m t start stop v du full.stages j upper
        es := margin :: es
    return es

def initial (p : Case) : Ends := Array.replicate (p.n+8) (0,0)

-- Scale 10^12 controls to 10^14, so the exact midpoints are integers.
def readLinear (p : Case) (text : String) : Option (List Slab) := do
  let mut prev := initial p
  let mut rows := #[]
  for line in text.trim.splitOn "\n" do
    let mut a := #[]
    for token in line.trim.splitOn " " do
      a := a.push (100*(← token.toInt?))
    guard (a.size == 2*prev.size)
    let curve := fun x y => Curve.mk x ((x+y)/2) y
    let b : Slab := (Array.range prev.size).map fun i =>
      ⟨curve prev[i]!.1 a[2*i]!, curve prev[i]!.2 a[2*i+1]!⟩
    prev := ends b
    rows := rows.push b
  return rows.toList

def window (p : Case) (lo hi : Int) : Window :=
  ⟨7,U/2,(lo+50000)*p.m/10000,(hi+50000)*p.m/10000⟩

def check (p : Case) (lo hi : Int) (samples : Option Grid) (text : String) : Bool :=
  ((lo+50000)*p.m % 10000 == 0) && ((hi+50000)*p.m % 10000 == 0) &&
  match samples, readLinear p text with
  | some tab, some rows =>
      (rows.length : Int) == (window p lo hi).late &&
      accepts (slab p tab) (window p lo hi) (initial p) rows
  | _, _ => false

def archive (p : Case) (text : String) := (readLinear p text).getD []

def Models (p : Case) (samples : Option Grid) (text : String) (x : Trace) : Prop :=
  (∀ tab, samples = some tab → ODEstep (archive p text) (slab p tab) x) ∧
  Joined x ∧ Passage x 7 (U/2) ∧ AtKnot x 0 (initial p)

def Interval (p : Case) (x : Trace) (lo hi : Int) : Prop :=
  (lo+50000)*p.m ≤ x.hitLo*10000 ∧ x.hitHi*10000 ≤ (hi+50000)*p.m

theorem checked_delay {p : Case} {lo hi : Int} {samples : Option Grid} {text : String}
    {x : Trace} (accept : check p lo hi samples text = true) (model : Models p samples text x) :
    Interval p x lo hi := by
  simp only [check, Bool.and_eq_true, beq_iff_eq] at accept
  obtain ⟨⟨a,b⟩,ok⟩ := accept
  obtain ⟨ode,j,pa,z⟩ := model
  cases samples with
  | none => contradiction
  | some tab =>
    cases hrows : readLinear p text with
    | none => rw [hrows] at ok; contradiction
    | some rows =>
      rw [hrows] at ok
      have h := (Bool.and_eq_true _ _).mp ok
      have localRows := ode tab rfl
      unfold archive at localRows
      rw [hrows] at localRows
      have iv := certificate (rows := rows) (w := window p lo hi) localRows j pa z h.2
      simp only [window] at iv
      unfold Interval
      omega
#print axioms checked_delay
end Delay.Smooth
