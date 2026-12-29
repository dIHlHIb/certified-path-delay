import Init
namespace Delay

def S : Int := 1000000000000
def half : Int := S / 2
structure Curve where
  a : Int
  b : Int
  c : Int
  deriving BEq, Inhabited, Repr
structure Box where
  lo : Curve
  hi : Curve
  deriving BEq, Inhabited, Repr
abbrev Slab := Array Box
abbrev Ends := Array (Int × Int)
abbrev Edge := Int × Int
abbrev Margins := Nat → Slab → Option (List Edge)
def Curve.eval (f : Curve) (a b : Int) : Int :=
  a*a*f.a + 2*a*b*f.b + b*b*f.c
def Box.side (x : Box) (s : Int) := if s > 0 then x.hi else x.lo
def Box.ordered (v : Box) : Bool :=
  v.lo.a ≤ v.hi.a && v.lo.b ≤ v.hi.b && v.lo.c ≤ v.hi.c
def starts (b : Slab) : Ends := b.map fun x => (x.lo.a,x.hi.a)
def ends (b : Slab) : Ends := b.map fun x => (x.lo.c,x.hi.c)
def gap (f : Curve) (scale : Int) (bound : Edge) : Edge :=
  (scale*(f.b-f.a)-bound.1, scale*(f.c-f.b)-bound.2)
def strict (e : Edge) : Bool := e.1 > 0 && e.2 > 0

-- floor/ceil of scaled observations at rational positions b/(a+b),
-- including a factor (a+b)^2. Continuity extends these comparisons.
structure Trace where
  floor : Nat → Nat → Int → Int → Int
  ceil : Nat → Nat → Int → Int → Int
  hitLo : Int
  hitHi : Int

def AtKnot (x : Trace) (k : Nat) (v : Ends) : Prop :=
  ∀ i (h : i < v.size), v[i].1 ≤ x.floor k i 1 0 ∧ x.ceil k i 1 0 ≤ v[i].2

def Tube (x : Trace) (k : Nat) (v : Slab) : Prop :=
  ∀ i (h : i < v.size) (a b : Int), 0 ≤ a → 0 ≤ b → 0 < a+b →
    v[i].lo.eval a b ≤ x.floor k i a b ∧ x.ceil k i a b ≤ v[i].hi.eval a b

def Joined (x : Trace) : Prop :=
  ∀ k i, x.floor k i 0 1 = x.floor (k+1) i 1 0 ∧ x.ceil k i 0 1 = x.ceil (k+1) i 1 0

-- First contact and current/chord estimates are external. An escape
-- forces a nonpositive affine combination of the two endpoint margins
-- for one face. A nonpositive endpoint alone also gives such weights.
def Escape (margins : Margins) (x : Trace) (k : Nat) (b : Slab) : Prop :=
  ∀ es, AtKnot x k (starts b) → b.all Box.ordered = true →
    margins k b = some es → ¬ Tube x k b →
    ∃ e ∈ es, ∃ a b : Int, 0 ≤ a ∧ 0 ≤ b ∧ 0 < a+b ∧ a*e.1 + b*e.2 ≤ 0

def ODEstep (rows : List Slab) (margins : Margins) (x : Trace) : Prop :=
  ∀ k b, rows[k]? = some b → Escape margins x k b

-- The same obligation on arbitrary slabs suffices for any archive.
theorem weaker {rows : List Slab} {margins : Margins} {x : Trace}
    (h : ∀ k b, Escape margins x k b) : ODEstep rows margins x :=
  fun k b _ => h k b
#print axioms weaker

theorem inside_ok {rows : List Slab} {margins : Margins} {x : Trace}
    (h : ∀ k b, rows[k]? = some b → Tube x k b) : ODEstep rows margins x :=
  fun k b row _ _ _ _ fail => absurd (h k b row) fail
#print axioms inside_ok

theorem inward {e : Edge} (ok : strict e = true) {a b : Int}
    (ha : 0 ≤ a) (hb : 0 ≤ b) (h : 0 < a+b) : 0 < a*e.1 + b*e.2 := by
  simp only [strict, Bool.and_eq_true, decide_eq_true_eq] at ok
  have h1 := Int.mul_nonneg ha (Int.le_of_lt ok.1)
  have h2 := Int.mul_nonneg hb (Int.le_of_lt ok.2)
  by_cases h' : a > 0
  · have := Int.mul_pos h' ok.1
    omega
  · have := Int.mul_pos (show 0 < b by omega) ok.2
    omega
#print axioms inward

def step (margins : Margins) (k : Nat) (prev : Ends) (b : Slab) : Bool :=
  prev == starts b && b.all Box.ordered &&
    match margins k b with
    | none => false
    | some es => es.length == 2*b.size && es.all strict

theorem step_sound {margins : Margins} {x : Trace} {k : Nat} {b : Slab}
    (ode : Escape margins x k b) (joins : Joined x) {prev : Ends} (init : AtKnot x k prev)
    (ok : step margins k prev b = true) : Tube x k b ∧ AtKnot x (k+1) (ends b) := by
  simp only [step, Bool.and_eq_true, beq_iff_eq] at ok
  obtain ⟨⟨heq,hord⟩,ok⟩ := ok
  subst prev
  have t : Tube x k b := by
    apply Classical.byContradiction
    intro fail
    split at ok
    · contradiction
    · rename_i es hs
      obtain ⟨e,mem,a,c,ha,hc,h,le⟩ := ode es init hord hs fail
      have all := (Bool.and_eq_true _ _).mp ok
      exact (Int.not_le_of_gt (inward (List.all_eq_true.mp all.2 e mem) ha hc h)) le
  refine ⟨t, ?_⟩
  intro i hi
  simp only [ends, Array.size_map] at hi
  have ht := t i hi 0 1 (by decide) (by decide) (by decide)
  rw [(joins k i).1, (joins k i).2] at ht
  simpa [ends,Curve.eval] using ht
#print axioms step_sound

-- Every reported endpoint is a knot. Keep one integer unit of uniform
-- separation, including between knots, so a tangency cannot be missed.
def below (f : Curve) (level : Int) : Bool :=
  f.a < level && f.b < level && f.c < level

theorem separation {f : Curve} {level a b : Int} (ha : 0 ≤ a) (hb : 0 ≤ b)
    (ok : below f level = true) :
    f.eval a b ≤ (a+b)*(a+b)*(level-1) := by
  simp only [below, Bool.and_eq_true, decide_eq_true_eq] at ok
  have u := Int.mul_le_mul_of_nonneg_left (show f.a ≤ level-1 by omega)
    (Int.mul_nonneg ha ha)
  have v := Int.mul_le_mul_of_nonneg_left (show f.b ≤ level-1 by omega)
    (Int.mul_nonneg (Int.mul_nonneg (show (0:Int) ≤ 2 by decide) ha) hb)
  have w := Int.mul_le_mul_of_nonneg_left (show f.c ≤ level-1 by omega)
    (Int.mul_nonneg hb hb)
  refine Int.le_trans (Int.add_le_add (Int.add_le_add u v) w) ?_
  rw [← Int.add_mul, ← Int.add_mul, Int.add_mul a b, Int.mul_add, Int.mul_add b,
      Int.mul_comm b a, show 2*a = a+a by omega, Int.add_mul a a b]
  rw [show a*a + (a*b+a*b) + b*b = a*a+a*b+(a*b+b*b) by omega]
  omega
#print axioms separation

structure Window where
  out : Nat
  level : Int
  early : Int
  late : Int
  deriving Repr

def event (w : Window) (k : Nat) (b : Slab) : Bool :=
  w.out < b.size && (w.early ≤ (k : Int) || below b[w.out]!.hi w.level) &&
    (w.late != (k : Int)+1 || w.level < b[w.out]!.lo.c)

-- A continuous trajectory with the indicated rounded observations and
-- rounded first hitting time has these properties. No barrier appears here.
structure Passage (x : Trace) (out : Nat) (level : Int) : Prop where
  initial : 0 ≤ x.hitLo
  exclude : ∀ k : Nat, (k : Int) ≤ x.hitLo →
    (∀ a b : Int, 0 ≤ a → 0 ≤ b → 0 < a+b →
      x.ceil k out a b ≤ (a+b)*(a+b)*(level-1)) → (k : Int)+1 ≤ x.hitLo
  cross : ∀ k : Nat, level < x.floor k out 0 1 → x.hitHi ≤ (k : Int)+1

def Progress (x : Trace) (w : Window) (k : Nat) : Prop :=
  min w.early (k : Int) ≤ x.hitLo ∧ (w.late ≤ (k : Int) → x.hitHi ≤ w.late)

theorem advance {w : Window} {x : Trace} (hp : Passage x w.out w.level)
    {k : Nat} {b : Slab} (t : Tube x k b) (h : Progress x w k)
    (ev : event w k b = true) : Progress x w (k+1) := by
  simp only [event, Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq, bne_iff_ne] at ev
  obtain ⟨⟨ho,early⟩,late⟩ := ev
  rw [getElem!_pos b w.out ho] at early late
  unfold Progress at *
  constructor
  · rcases early with a | e
    · omega
    · by_cases a : w.early ≤ (k : Int)
      · omega
      have next := hp.exclude k (by omega) (fun a b ha hb hab =>
        Int.le_trans (t _ ho a b ha hb hab).2 (separation ha hb e))
      omega
  · intro le
    by_cases a : w.late ≤ (k : Int)
    · exact h.2 a
    have cross := (t _ ho 0 1 (by decide) (by decide) (by decide)).1
    simp only [Curve.eval, Int.mul_zero, Int.zero_mul, Int.one_mul, Int.add_zero, Int.zero_add] at cross
    have := hp.cross k (Int.lt_of_lt_of_le (late.resolve_left (by omega)) cross)
    omega
#print axioms advance

def replay (margins : Margins) (w : Window) : List Slab → Nat → Ends → Bool
  | [], k, _ => w.late ≤ (k : Int)
  | b::bs, k, prev =>
    if step margins k prev b && event w k b then replay margins w bs (k+1) (ends b)
    else false

def accepts (margins : Margins) (w : Window) (init : Ends) (rows : List Slab) : Bool :=
  0 < w.late && w.early < w.late && replay margins w rows 0 init

theorem replay_cons {m : Margins} {w : Window} {b : Slab} {bs : List Slab}
    {k : Nat} {prev : Ends} (ok : replay m w (b::bs) k prev = true) :
    step m k prev b = true ∧ event w k b = true ∧ replay m w bs (k+1) (ends b) = true := by
  rw [replay] at ok
  split at ok
  · rename_i both
    obtain ⟨s,e⟩ := (Bool.and_eq_true _ _).mp both
    exact ⟨s,e,ok⟩
  · contradiction

theorem certificate {x : Trace} {w : Window} {margins : Margins} {init : Ends} {rows : List Slab}
    (ode : ODEstep rows margins x) (joins : Joined x) (passage : Passage x w.out w.level)
    (start : AtKnot x 0 init) (ok : accepts margins w init rows = true) :
    w.early ≤ x.hitLo ∧ x.hitHi ≤ w.late := by
  simp only [accepts, Bool.and_eq_true, decide_eq_true_eq] at ok
  obtain ⟨⟨hl,hed⟩,ok⟩ := ok
  have inv : Progress x w 0 := by
    have := passage.initial
    simp [Progress] <;> omega
  have localRows : ∀ i b, rows[i]? = some b → Escape margins x (0+i) b := by
    simpa only [Nat.zero_add] using ode
  clear ode
  generalize 0 = k at start inv ok localRows
  induction rows generalizing k init with
  | nil =>
    simp only [replay, decide_eq_true_eq] at ok
    unfold Progress at inv
    omega
  | cons b bs ih =>
    obtain ⟨s,e,tail⟩ := replay_cons ok
    obtain ⟨t,j⟩ := step_sound (localRows 0 b rfl) joins start s
    have rest : ∀ i v, bs[i]? = some v → Escape margins x (k+1+i) v := by
      intro i v row
      rw [show k+1+i = k+(i+1) by omega]
      exact localRows (i+1) v row
    exact ih (k+1) j (advance passage t inv e) tail rest
#print axioms certificate

end Delay
