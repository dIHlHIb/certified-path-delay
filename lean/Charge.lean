import Fixed
namespace Delay.Smooth

-- Closed intervals at scale U. All divisions here have positive divisors.
abbrev R := Edge
def U : Int := 100000000000000
def pin (x : Int) : R := (x,x)
def zero := pin 0
def one := pin U
def hull (a b : R) : R := (min a.1 b.1, max a.2 b.2)
def neg (a : R) : R := (-a.2,-a.1)
def add (a b : R) : R := (a.1+b.1,a.2+b.2)
def sub (a b : R) : R := (a.1-b.2,a.2-b.1)
def scale (k : Int) (a : R) : R := (k*a.1,k*a.2) -- k nonnegative
def divide (a : R) (k : Int) : R := (a.1/k,up a.2 k)
def mul (a b : R) : R :=
  if a == zero || b == zero then zero else
  let p := a.1*b.1
  let q := a.1*b.2
  let r := a.2*b.1
  let s := a.2*b.2
  (min (min p q) (min r s) / U, up (max (max p q) (max r s)) U)
def ratio (a b : R) : R :=
  (a.1*U / (if a.1 < 0 then b.1 else b.2), up (a.2*U) (if a.2 < 0 then b.2 else b.1))

-- Separate 10^17 scale for the log residual. Reduce the argument to
-- [1,2], then use the odd powers through 39 and one upper tail unit.
def L : Int := 100000000000000000
def series (a b : Int) : R := Id.run do
  let v := (a-b)*L/(a+b)
  let w := v+1
  let mut p := v
  let mut q := w
  let mut lo := 0
  let mut hi := 0
  for j in [:20] do
    let n := 2*(j:Int)+1
    lo := lo+p/n
    hi := hi+up q n
    p := (p*v/L)*v/L
    q := up (up (q*w) L * w) L
  return (2*lo,2*hi+1)

def logTwo := series 2 1
def residual (a x : Int) : Option R := do
  guard (0 < a && a < 50*U)
  let mut y := pin ((2*a-40*x)*(L/U))
  let mut m := a
  let mut b := U
  for _ in [:48] do
    if m < b then
      m := 2*m
      y := sub y logTwo
    else if 2*b < m then
      b := 2*b
      y := add y logTwo
    else break
  guard (b ≤ m && m ≤ 2*b)
  return add y (series m b)

def G : Int := 20000
def delta := U/G
abbrev Grid := Array (R × R)

-- Hints have no authority. Recheck both inequalities before using a knot.
def grid (hints : String) : Option Grid := do
  let mut out := #[]
  for s in hints.trim.splitOn "\n" do
    let hint ← s.toInt?
    let x := ((out.size:Int)-G)*delta
    let a := max 0 (hint-100)
    let b := hint+101
    guard (0 ≤ hint && hint < 45*U)
    if a > 0 then guard ((← residual a x).2 ≤ 0)
    guard (0 ≤ (← residual b x).1)
    let q := (a,b)
    out := out.push (q, divide (mul q (add q one)) 400)
  guard (out.size == 60001)
  return out

def interp (tab : Grid) (charge : Bool) (x : Int) : Option R := do
  guard (x ≤ 2*U)
  let get := fun i => if charge then tab[i]!.1 else tab[i]!.2
  if x < -U then return (0,(get 0).2)
  let i := ((x+U)/delta).toNat
  let a := get i
  if i == 60000 then return a
  let b := get (i+1)
  let f := (x+U)%delta
  let l := ((delta-f)*a.1 + f*b.1)/delta
  let h := up ((delta-f)*a.2 + f*b.2) delta
  return (if charge then max 0 (l-up (15*U) (G*G)) else l-up U (4*G*G),h)

def charges (tab : Grid) (x : R) : Option R := do
  let a ← interp tab true x.1
  let b ← interp tab true x.2
  guard (0 ≤ a.1 && a.1 ≤ b.2)
  return (a.1,b.2)

-- Integer Newton proposals followed by an adjacent-squares check.
def root (a : Int) : Option Int := do
  guard (0 < a)
  let t := U*a
  let mut r := U
  for _ in [:9] do
    let next := (r+t/r)/2
    if r == next then break
    r := next
  guard (0 < r && r*r ≤ t && t < (r+1)*(r+1))
  return r

def overlap : Int := U/25
def junction (v : R) : Option R := do
  let lo ← root (U+v.1)
  let hi ← root (U+v.2)
  return ratio (pin overlap) (lo,hi+1)

-- The gate term is common to the forward and reverse channels.
def extreme (tab : Grid) (gate : R) (d s : Int) (high : Bool) : Option Int := do
  let w := if high == decide (d ≥ s) then gate.2 else gate.1
  let p := 6*(d+s)
  let l := w+p/100
  let h := w+up p 100
  if high then
    return (← interp tab false (h-s)).2 - (← interp tab false (l-d)).1
  else
    return (← interp tab false (l-s)).1 - (← interp tab false (h-d)).2

def channel (tab : Grid) (g d s t : R) (k : Int) : Option R := do
  let gate := sub g t
  let l ← extreme tab gate d.1 s.2 false
  let h ← extreme tab gate d.2 s.1 true
  guard (l ≤ h)
  return (l*k/100, up (h*k) 100)

-- Outward bounds on the two W derivatives and the sum derivative.
def factor (v : Int) (kind : Nat) : R :=
  let sqr := divide (pin (v*v)) U
  if kind == 2 then divide (scale 4 (sub one sqr)) 3 else
  let cube := divide (scale v sqr) U
  let lead := if kind == 0 then sub (pin (2*U)) (scale 4 sqr)
              else sub (pin (8*v)) (scale 7 sqr)
  divide (scale 4 (add lead (scale 2 cube))) 15

def deriv (v : R) (kind : Nat) := hull (factor v.1 kind) (factor v.2 kind)
def frac (y x : R) : R := (y.1*U/(y.1+x.2), up (y.2*U) (y.2+x.1))
def percent (k : Int) (v : R) := divide (scale k v) 100

-- Rows and columns in D,S,G order, before reversing the gate signs.
def jac (tab : Grid) (gate d s t : R) : Option (Array R) := do
  let h := sub gate t
  let qs ← charges tab (sub (add h (percent 6 d)) (percent 94 s))
  let qd ← charges tab (sub (add h (percent 6 s)) (percent 94 d))
  let halfU := pin (U/2)
  let x := add qs halfU
  let y := add qd halfU
  let v := frac y x
  let u := frac x y
  let dx := percent 3 (frac qs halfU)
  let dy := percent 3 (frac qd halfU)
  let cap := pin overlap
  let mut mat := #[]
  for r in [:3] do
    let a := mul dx (if r == 1 then deriv u 1 else deriv v r)
    let b := mul dy (if r == 0 then deriv v 1 else deriv u (if r == 1 then 0 else 2))
    let a := if r < 2 then neg a else a
    let b := if r < 2 then neg b else b
    let cd := sub (percent 6 a) (percent 94 b)
    let cs := sub (percent 6 b) (percent 94 a)
    let cg := add a b
    if r == 0 then
      mat := ((mat.push (add (add cd cap) (← junction d))).push cs).push (sub cg cap)
    else if r == 1 then
      mat := ((mat.push cd).push (add (add cs cap) (← junction s))).push (sub cg cap)
    else
      mat := ((mat.push (sub cd cap)).push (sub cs cap)).push (add cg (scale 2 cap))
  return mat
end Delay.Smooth
