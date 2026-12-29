import Certificate
namespace Delay

def flat (x : Int) : Curve := ⟨x,x,x⟩
def fixed (p : Curve) : Box := ⟨p,p⟩
def Curve.zip (f g : Curve) (op : Int → Int → Int) : Curve :=
  ⟨op f.a g.a, op f.b g.b, op f.c g.c⟩
def Curve.map (f : Curve) (op : Int → Int) : Curve := ⟨op f.a,op f.b,op f.c⟩
def Curve.high (f : Curve) := max (max f.a f.b) f.c
def Curve.low (f : Curve) := min (min f.a f.b) f.c
def Curve.bend (f : Curve) := f.a+f.c-2*f.b
def Curve.span (f : Curve) := f.c-f.a
def absI (x : Int) : Int := x.natAbs
def sq (x : Int) := x*x
def hinge (x : Int) := sq (max 0 x)
def up (n d : Int) := -((-n) / d)
def ramp (m : Int) (k : Nat) : Box :=
  let value := fun (j : Int) => min S ((2*k+j)*(S/(20*m)))
  fixed ⟨value 0,value 1,value 2⟩

-- Transfer four controls per observation, in wire order, explicitly
-- reusing the previous endpoints for the left controls.
def makeSlab (prev : Ends) (v : Array Int) : Slab :=
  (Array.range prev.size).map fun i =>
    ⟨⟨prev[i]!.1,v[4*i]!,v[4*i+1]!⟩,⟨prev[i]!.2,v[4*i+2]!,v[4*i+3]!⟩⟩

def readRows (init : Ends) (s : String) (diff : Bool) : Option (List Slab) := do
  let mut prev := init
  let mut sums := Array.replicate 5 (Array.replicate (4*init.size) (0:Int))
  let mut rows := #[]
  for line in s.trim.splitOn "\n" do
    let mut v := #[]
    for word in line.splitOn " " do
      v := v.push (← word.toInt?)
    guard (v.size == 4*init.size)
    if diff then
      for j in [:5] do
        let old := sums[j]!
        for i in [:v.size] do
          v := v.set! i (v[i]! + old[i]!)
        sums := sums.set! j v
    let b := makeSlab prev v
    prev := ends b
    rows := rows.push b
  return rows.toList

-- Acceptance requires a successful decode, with no assumption about
-- the producer of the data.
def validate (margins : Margins) (w : Window) (init : Ends)
    (text : String) (diff : Bool) : Bool :=
  match readRows init text diff with
  | none => false
  | some bs => accepts margins w init bs

theorem valid_sound {x : Trace} {w : Window} {margins : Margins} {init : Ends}
    {text : String} {diff : Bool}
    (ode : ODEstep ((readRows init text diff).getD []) margins x) (joins : Joined x)
    (passage : Passage x w.out w.level) (start : AtKnot x 0 init)
    (ok : validate margins w init text diff = true) :
    w.early ≤ x.hitLo ∧ x.hitHi ≤ w.late := by
  unfold validate at ok
  split at ok
  · contradiction
  · rename_i rows decoded
    rw [decoded] at ode
    exact certificate (rows := rows) ode joins passage start ok
#print axioms valid_sound
namespace Eight
def low := 32*S/100
def mid := 35*S/100
def high := 38*S/100
def unit := 400*S*S

structure Param where
  n : Int
  p : Int
  a : Edge
  b : Edge
  deriving Inhabited

-- Determinants for the tridiagonal matrix scaled by 100. Row i of
-- the inverse uses leading and trailing principal minors. After
-- cancellation y_i has the first row of the trailing inverse.
def minor (c : Int) : Nat → Int
  | 0 => 1
  | 1 => 100
  | n+2 => 100*minor c (n+1) - c*c*minor c n

structure Row where
  den : Int
  coeff : Array Int
  input : Int
  numW : Int
  denW : Int
  deriving Inhabited

def row (c : Int) (t : Nat) : Row :=
  let i := t%8
  let cof := fun (j : Nat) =>
    (-c)^(max i j-min i j)*minor c (min i j)*minor c (7-max i j)
  let a := fun j => if t<8 then 100*cof j else
    if j<i then 0 else 100*(-c)^(j-i)*minor c (7-j)
  ⟨minor c (if t<8 then 8 else 8-i), (Array.range 8).map a,
   if t<8 then -c*cof 0 else 0, c*minor c (7-i), minor c (8-i)⟩

-- Check A M = I and the input column by integer cross multiplication.
-- Check the cancellation recurrence for the pair observations.
def rowOK (c : Int) (i : Nat) : Bool :=
  let r := row c i
  let y := row c (i+8)
  let atCol := fun (j : Nat) =>
    if j == 8 then r.input else r.coeff[j]!
  let prev := fun (j : Nat) =>
    if i == 0 then (if j == 8 then r.den else 0)
    else if j == 8 then (row c (i-1)).input else (row c (i-1)).coeff[j]!
  0 < r.den && 0 < y.den && 0 < r.numW && r.denW == y.den &&
  100*r.input == -c*r.coeff[0]! &&
  (List.range 8).all (fun j =>
    let l := if j == 0 then 0 else r.coeff[j-1]!
    let h := if j == 7 then 0 else r.coeff[j+1]!
    100*r.coeff[j]! + c*(l+h) == (if i == j then 100*r.den else 0)) &&
  (List.range 9).all fun j =>
    let z := if j == 8 then y.input else y.coeff[j]!
    z*r.den == r.denW*atCol j + r.numW*prev j

def piece (terms : List (Int × Int × Int)) (l r : Int) :=
  let (a,b,c) := terms.foldl (fun (a,b,c) (k,h,d) =>
    if d*(l+r-2*h)>0 then (a+k,b+k*h,c+k*h*h) else (a,b,c))
    ((0,0,0) : Int × Int × Int)
  if a < 0 && a*r ≤ b && b ≤ a*l then c+up (b*b) (-a)
  else c + max (l*(a*l-2*b)) (r*(a*r-2*b))

def current (s x l h : Int) (p : Param) : Int :=
  let a := if s*(S-x)<0 then p.a.2 else p.a.1
  let b := if s*x≥0 then p.b.2 else p.b.1
  let h2 := a+S-x
  let h3 := S-b
  let h4 := h3-x
  let v := if s>0 then h else l
  let base := s*(p.n*(hinge (v-a)-hinge (v-h2))-p.p*(hinge (h3-v)-hinge (h4-v)))
  if (0 ≤ x && x ≤ S) || l == h then base else
    let terms := [(s*p.n,a,1),(-s*p.n,h2,1),(-s*p.p,h3,-1),(s*p.p,h4,-1)]
    let cuts := (l :: h :: ([a,h2,h3,h4].filter fun z => l<z && z<h)).mergeSort
    (cuts.zip cuts.tail).foldl (fun z (lo,hi) =>
      if lo < hi then max z (piece terms lo hi) else z) base

def enclose (s : Int) (gate drain : Box) (p : Param) : Edge :=
  let x := drain.side (-s)
  let l := gate.lo
  let u := gate.hi
  let d := max (absI l.span) (absI u.span)
  let h := max (absI l.bend) (absI u.bend)
  let e := max (absI (l.span+x.span)) (absI (u.span+x.span))
  let g := max (absI (l.bend+x.bend)) (absI (u.bend+x.bend))
  let pad := 98*(3*S*(h+g)+d*d+e*e)
  (pad+4*current s x.a l.a u.a p,pad+4*current s x.c l.c u.c p)

def valid (b : Box) : Bool := b.ordered && -low ≤ b.lo.low && b.hi.high ≤ S+low
def restrictBand (b : Box) (s : Int) (v : Curve) (den : Int) (force : Bool) : Box :=
  let alt := if s < 0 then Box.mk (v.zip b.hi (fun n y => min (n/den) y)) b.hi
    else Box.mk b.lo (v.zip b.lo (fun n y => max (up n den) y))
  if valid alt && (force || s*(v.a-den*(b.side s).a) < 0) then alt else b

structure Case where
  coupling : Int
  paired : Bool
  m : Int
  params : Array Param

def problem (c m : Int) (choice : List Bool) (point : Option Edge := none) : Case :=
  let params := (Array.range 8).map fun i =>
    let n := if i%2 == 0 then 56 else 42
    match point with
    | some (a,b) => Param.mk n (98-n) (a,a) (b,b)
    | none =>
      let drive := match choice[i]? with
        | some false => (low,mid)
        | some true => (mid,high)
        | none => (low,high)
      Param.mk n (98-n) drive (low,high)
  ⟨c,point.isNone,m,params⟩

def count (p : Case) := if p.paired then 16 else 8
def initial (p : Case) : Ends := Array.replicate (count p) (0,0)

-- Sign-specific upper bounds. Cache both signs on unprojected devices.
def slab (p : Case) : Margins :=
  let rows := (Array.range (count p)).map (row p.coupling)
  fun k b => do
    guard (b.size == count p && p.m > 0 && S % (20*p.m) == 0)
    let x := #[ramp p.m k] ++ b.extract 0 8
    guard (x.all valid)
    let cache := (Array.range 8).map fun j =>
      (enclose (-1) x[j]! x[j+1]! p.params[j]!,enclose 1 x[j]! x[j+1]! p.params[j]!)
    let mut es := []
    for t in [:b.size] do
      let i := t%8
      let r := rows[t]!
      for s in [(-1:Int),1] do
        let f := b[t]!.side s
        let mut limits := x
        if t < 8 then
          limits := limits.set! (i+1) (fixed f)
          if p.paired && i>0 then
            let diff := (b[8+i]!.side s).zip f fun y z => r.denW*(y-z)
            limits := limits.set! i (restrictBand x[i]! s diff r.numW false)
        else
          let diff := f.zip (x[i]!.side s) fun y z => r.denW*y-r.numW*z
          limits := limits.set! (i+1) (restrictBand x[i+1]! (-s) diff r.denW true)
        let term := if (k:Int) < 10*p.m then s*r.input*(unit/10) else 0
        let mut l := term
        let mut h := term
        for j in [:8] do
          let a := s*r.coeff[j]!
          if a != 0 then
            let (u,v) := if j+1<i || j>i+1 then
                (if a>0 then cache[j]!.2 else cache[j]!.1)
              else enclose (if a>0 then 1 else -1) limits[j]! limits[j+1]! p.params[j]!
            l := l+absI a*u
            h := h+absI a*v
        es := gap f (s*2*p.m*(unit/S)*r.den) (l,h) :: es
    return es

def window (p : Case) (lo hi : Int) : Window :=
  ⟨7,half,(lo+50000)*p.m/10000,(hi+50000)*p.m/10000⟩

def check (p : Case) (lo hi : Int) (data : String) :=
  ((lo+50000)*p.m % 10000 == 0) && ((hi+50000)*p.m % 10000 == 0) &&
    validate (slab p) (window p lo hi) (initial p) data true

def archive (p : Case) (data : String) := (readRows (initial p) data true).getD []

def Models (p : Case) (data : String) (x : Trace) : Prop :=
  ODEstep (archive p data) (slab p) x ∧ Joined x ∧ Passage x 7 half ∧ AtKnot x 0 (initial p)

-- Delays are in 10^(-4) ps. Clear the denominator m, subtract 5 ps.
def Interval (p : Case) (x : Trace) (lo hi : Int) : Prop :=
  (lo+50000)*p.m ≤ x.hitLo*10000 ∧ x.hitHi*10000 ≤ (hi+50000)*p.m

theorem checked_delay {p : Case} {x : Trace} {lo hi : Int} {data : String}
    (accept : check p lo hi data = true) (model : Models p data x) : Interval p x lo hi := by
  simp only [check, Bool.and_eq_true, beq_iff_eq] at accept
  obtain ⟨⟨a,b⟩,h⟩ := accept
  obtain ⟨ode,j,pa,z⟩ := model
  have iv := valid_sound (text := data) (diff := true) ode j (w := window p lo hi) pa z h
  simp only [window] at iv
  unfold Interval
  omega
#print axioms checked_delay
end Eight
end Delay
