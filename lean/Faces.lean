import Smooth
namespace Delay

-- Order and compactness facts about one closed time interval. Only
-- signs of slacks and rates are recorded as integers, not the time.
structure Segment where
  T : Type
  le : T → T → Prop
  first : T
  refl : ∀ t, le t t
  trans : ∀ {t u v}, le t u → le u v → le t v
  antisymm : ∀ {t u}, le t u → le u t → t = u
  closed : (T → Prop) → Prop
  whole : closed (fun _ => True)
  meet : ∀ {p q}, closed p → closed q → closed (fun t => p t ∧ q t)
  compact : ∀ p, closed p → p first → ∀ u,
    ∃ t, le t u ∧ p t ∧ ∀ v, le v u → p v → le v t

def Segment.Right (s : Segment) (t : s.T) (p : s.T → Prop) : Prop :=
  ∀ u, ¬ s.le u t → ∃ v, ¬ s.le v t ∧ s.le v u ∧
    ∀ w, ¬ s.le w t → s.le w v → p w

theorem Segment.inter {s : Segment} {t} {p q : s.T → Prop}
    (a : s.Right t p) (b : s.Right t q) : s.Right t (fun v => p v ∧ q v) := by
  intro u hu
  obtain ⟨v,hv,vu,hp⟩ := a u hu
  obtain ⟨z,hz,zv,hq⟩ := b v hv
  exact ⟨z,hz,s.trans zv vu,fun w hw wz => ⟨hp w hw (s.trans wz zv), hq w hw wz⟩⟩
#print axioms Segment.inter

def feasible (s : Segment) (slack : Nat → s.T → Int) : Nat → s.T → Prop
  | 0, _ => True
  | i+1, t => feasible s slack i t ∧ 0 ≤ slack i t

-- External enclosure obligation at a feasible contact. A nonpositive
-- slack derivative must be compatible with the computed margin.
def Weak (e : Edge) : Prop :=
  ∃ a b : Int, 0 ≤ a ∧ 0 ≤ b ∧ 0 < a+b ∧ a*e.1 + b*e.2 ≤ 0

structure Faces (es : List Edge) where
  s : Segment
  slack : Nat → s.T → Int
  rate : Nat → s.T → Int
  init : feasible s slack es.length s.first
  closed : ∀ i, i < es.length → s.closed (fun t => 0 ≤ slack i t)
  continuous : ∀ i, i < es.length → ∀ t, 0 < slack i t →
    s.Right t (fun w => 0 ≤ slack i w)
  derivative : ∀ i, i < es.length → ∀ t, slack i t = 0 → 0 < rate i t →
    s.Right t (fun w => 0 ≤ slack i w)
  estimate : ∀ i (hi : i < es.length) t, feasible s slack es.length t →
    slack i t = 0 → rate i t ≤ 0 → Weak es[i]

namespace Faces
variable {es : List Edge} (f : Faces es)

theorem closedSet (n : Nat) (hn : n ≤ es.length) :
    f.s.closed (feasible f.s f.slack n) := by
  induction n with
  | zero => exact f.s.whole
  | succ i ih =>
    change f.s.closed (fun t => feasible f.s f.slack i t ∧ 0 ≤ f.slack i t)
    exact f.s.meet (ih (by omega)) (f.closed i hn)
#print axioms closedSet

theorem coordinate {t : f.s.T} {n : Nat} (ok : feasible f.s f.slack n t)
    (i : Nat) (hi : i < n) : 0 ≤ f.slack i t := by
  induction n with
  | zero => omega
  | succ n ih =>
    rw [feasible] at ok
    by_cases h : i = n
    · subst i
      exact ok.2
    · exact ih ok.1 (by omega)
#print axioms coordinate

theorem localStep (strong : ¬ ∃ e ∈ es, Weak e) (t : f.s.T)
    (ok : feasible f.s f.slack es.length t) (n : Nat) (hn : n ≤ es.length) :
    f.s.Right t (feasible f.s f.slack n) := by
  induction n with
  | zero => exact fun u hu => ⟨u,hu,f.s.refl u,fun _ _ _ => True.intro⟩
  | succ i ih =>
    change f.s.Right t (fun w => feasible f.s f.slack i w ∧ 0 ≤ f.slack i w)
    apply Segment.inter (ih (by omega))
    have h := f.coordinate ok i hn
    by_cases eq : f.slack i t = 0
    · apply f.derivative i hn t eq
      apply Int.lt_of_not_ge
      intro bad
      exact strong ⟨_,List.getElem_mem hn,f.estimate i hn t ok eq bad⟩
    · exact f.continuous i hn t (by omega)
#print axioms localStep

-- Maximize the closed feasible set up to the alleged escape time.
-- If the maximum is earlier, all faces allow a common step to the right.
theorem confine (strong : ¬ ∃ e ∈ es, Weak e) (u : f.s.T) :
    feasible f.s f.slack es.length u := by
  obtain ⟨t,tu,ok,last⟩ :=
    f.s.compact _ (f.closedSet es.length (Nat.le_refl _)) f.init u
  by_cases equal : u = t
  · rw [equal]
    exact ok
  · have later : ¬ f.s.le u t := by
      intro le
      exact equal (f.s.antisymm le tu)
    obtain ⟨v,hv,vu,good⟩ := f.localStep strong t ok _ (Nat.le_refl _) u later
    exact False.elim (hv (last v vu (good v hv (f.s.refl v))))
#print axioms confine
end Faces

-- Supply the local signs on a trajectory through each archived slab and link
-- simultaneous feasibility to the rounded observations.
def LocalModel (rows : List Slab) (margins : Margins) (x : Trace) : Prop :=
  ∀ k b, rows[k]? = some b → ∀ es, AtKnot x k (starts b) → b.all Box.ordered = true →
    margins k b = some es → ∃ f : Faces es,
      (∀ t, feasible f.s f.slack es.length t) → Tube x k b

theorem fromFaces {rows : List Slab} {m : Margins} {x : Trace}
    (h : LocalModel rows m x) : ODEstep rows m x := by
  intro k b row es init ord tests escape
  obtain ⟨f,read⟩ := h k b row es init ord tests
  apply Classical.byContradiction
  intro strong
  exact escape (read (f.confine strong))
#print axioms fromFaces

theorem Eight.ofFaces {p : Eight.Case} {data : String} {x : Trace}
    (h : LocalModel (Eight.archive p data) (Eight.slab p) x) (j : Joined x) (pa : Passage x 7 half)
    (z : AtKnot x 0 (Eight.initial p)) : Eight.Models p data x :=
  ⟨fromFaces h,j,pa,z⟩
#print axioms Eight.ofFaces

theorem Smooth.ofFaces {p : Smooth.Case} {samples : Option Smooth.Grid} {text : String} {x : Trace}
    (h : ∀ tab, samples = some tab → LocalModel (Smooth.archive p text) (Smooth.slab p tab) x)
    (j : Joined x) (pa : Passage x 7 (Smooth.U/2)) (z : AtKnot x 0 (Smooth.initial p)) :
    Smooth.Models p samples text x :=
  ⟨fun tab eq => fromFaces (h tab eq),j,pa,z⟩
#print axioms Smooth.ofFaces
end Delay
