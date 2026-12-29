import Bounds
namespace Delay.Eight

-- Voltage values need only an order, with constants embedded at scale S.
structure Voltage (V : Type) [LE V] where
  atUnit : Int → V
  mono : ∀ {x y}, x ≤ y → atUnit x ≤ atUnit y
  trans : ∀ {x y z : V}, x ≤ y → y ≤ z → x ≤ z
  total : ∀ x y : V, x ≤ y ∨ y ≤ x

variable {V : Type} [LE V] (v : Voltage V)
def Inside (x : V) (r : Edge) : Prop := v.atUnit r.1 ≤ x ∧ x ≤ v.atUnit r.2

def Member (a b : Nat → V) (p : Case) : Prop :=
  ∀ i, i < 8 → Inside v (a i) p.params[i]!.a ∧ Inside v (b i) p.params[i]!.b

def drive (tag : Bool) : Edge := if tag then (mid,high) else (low,mid)
def axis (i : Nat) (u w z : Bool) : Edge :=
  match i with
  | 0 => drive u
  | 1 => drive w
  | 2 => drive z
  | _ => (low,high)

theorem ranges : ∀ u w z : Bool, (List.range 8).all (fun i =>
    let p := problem 18 40 [u,w,z]
    p.params[i]!.a == axis i u w z && p.params[i]!.b == (low,high)) = true := by
  decide +kernel
#print axioms ranges

theorem liftInside {x : V} {r s : Edge} (h : Inside v x r) (c : contains s r = true) :
    Inside v x s := by
  simp only [contains, Bool.and_eq_true, decide_eq_true_eq] at c
  exact ⟨v.trans (v.mono c.1) h.1,v.trans h.2 (v.mono c.2)⟩
#print axioms liftInside

theorem chooseHalf {x : V} (h : Inside v x (low,high)) : ∃ u, Inside v x (drive u) := by
  rcases v.total x (v.atUnit mid) with a | a
  · exact ⟨false,h.1,a⟩
  · exact ⟨true,a,h.2⟩
#print axioms chooseHalf

theorem fixedCell (a b : Nat → V)
    (h : ∀ i, i < 8 → Inside v (a i) (low,high) ∧ Inside v (b i) (low,high)) :
    ∃ u w z, Member v a b (selectCell u w z) := by
  obtain ⟨u,hu⟩ := chooseHalf v (h 0 (by decide)).1
  obtain ⟨w,hw⟩ := chooseHalf v (h 1 (by decide)).1
  obtain ⟨z,hz⟩ := chooseHalf v (h 2 (by decide)).1
  refine ⟨u,w,z,?_⟩
  intro i hi
  have mem := List.mem_range.mpr hi
  have sel := List.all_eq_true.mp (cover u w z) i mem
  have eq := List.all_eq_true.mp (ranges u w z) i mem
  simp only [Bool.and_eq_true, beq_iff_eq] at eq sel
  rw [eq.1,eq.2] at sel
  refine ⟨liftInside v ?_ sel.1, liftInside v (h i hi).2 sel.2⟩
  match i with
  | 0 => exact hu
  | 1 => exact hw
  | 2 => exact hz
  | _+3 => exact (h _ hi).1
#print axioms fixedCell

theorem wholeBox {A D : Type} [LE D] [Sub D] (s : Scale D) (delay : A → D)
    (best worst : D) (ext : Extrema delay best worst) (f g : A)
    (a b : A → Nat → V)
    (box : ∀ t i, i < 8 → Inside v (a t i) (low,high) ∧ Inside v (b t i) (low,high))
    (outer : ∀ t u w z, Member v (a t) (b t) (selectCell u w z) →
      Realizes s (delay t) 40 (Models (selectCell u w z) (selectCellData u w z)))
    (early : Realizes s (delay f) 100 (Models stressF stressFData))
    (late : Realizes s (delay g) 100 (Models stressS stressSData)) :
    Result s delay best worst 412000 585500 429300 519300 90000 347 180 1928 := by
  refine square18 s delay best worst ext f g ?_ early late
  intro t
  obtain ⟨u,w,z,mem⟩ := fixedCell v (a t) (b t) (box t)
  exact ⟨u,w,z,outer t u w z mem⟩
#print axioms wholeBox
end Delay.Eight
