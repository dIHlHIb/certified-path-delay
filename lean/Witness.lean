import Interface
import Smooth

namespace Delay

-- Follow the lower controls, then hold the last endpoint. Missing
-- coordinates are zero on both sides of a join.
def lowerCurve : Ends → List Slab → Nat → Nat → Curve
  | prev, [], _, i => flat (prev[i]?.getD (0,0)).1
  | _, b::_, 0, i => (b[i]?.getD default).lo
  | _, b::bs, k+1, i => lowerCurve (ends b) bs k i

def above (out : Nat) (level : Int) (b : Slab) : Bool :=
  level < (b[out]?.getD default).lo.c

-- Scaled rational readings are already integers. Use the two knots
-- of the first step whose lower endpoint is strictly above the level.
def lowerTrace (init : Ends) (rows : List Slab) (out : Nat) (level : Int) : Trace :=
  let read := fun k i => (lowerCurve init rows k i).eval
  let k : Int := rows.findIdx (above out level)
  ⟨read,read,k,k+1⟩

namespace Lower
variable {init : Ends} {rows : List Slab} {m : Margins} {w : Window} {t : Nat}

theorem atRow {k : Nat} {b : Slab} (row : rows[k]? = some b) (i : Nat) :
    lowerCurve init rows k i = (b[i]?.getD default).lo := by
  induction rows generalizing init k with
  | nil => simp at row
  | cons v vs ih =>
    cases k with
    | zero =>
      simp at row
      subst v
      rfl
    | succ k => exact ih (init := ends v) (k := k) row

-- The first two facts include indices beyond the end of the archive.
structure Shape (init : Ends) (rows : List Slab) (w : Window) (t : Nat) : Prop where
  start : ∀ i, (lowerCurve init rows 0 i).a = (init[i]?.getD (0,0)).1
  join : ∀ k i, (lowerCurve init rows k i).c = (lowerCurve init rows (k+1) i).a
  ordered : ∀ b ∈ rows, b.all Box.ordered = true
  high : (t : Int) < w.late → ∃ b ∈ rows, above w.out w.level b = true

theorem shape (ok : replay m w rows t init = true) : Shape init rows w t := by
  induction rows generalizing t init with
  | nil =>
    simp only [replay, decide_eq_true_eq] at ok
    exact ⟨fun _ => rfl, fun _ _ => rfl, by simp, fun h => absurd h (Int.not_lt.mpr ok)⟩
  | cons b bs ih =>
    obtain ⟨s,e,r⟩ := replay_cons ok
    have tail := ih r
    simp only [step, Bool.and_eq_true, beq_iff_eq] at s
    obtain ⟨⟨rfl,ord⟩,_⟩ := s
    refine ⟨?_,?_,?_,?_⟩
    · intro i
      simp only [lowerCurve, starts, Array.getElem?_map]
      cases b[i]? <;> rfl
    · intro k i
      cases k with
      | zero =>
        rw [lowerCurve, lowerCurve, tail.start]
        simp only [ends, Array.getElem?_map]
        cases b[i]? <;> rfl
      | succ k => exact tail.join k i
    · simpa only [List.forall_mem_cons] using And.intro ord tail.ordered
    · intro before
      by_cases last : w.late = (t : Int)+1
      · simp only [event, Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq, bne_iff_ne] at e
        have ho := e.1.1
        refine ⟨b,List.mem_cons_self ..,?_⟩
        simpa only [above,Array.getElem?_eq_getElem ho,Option.getD_some,
          decide_eq_true_eq,getElem!_pos b w.out ho] using e.2.resolve_left (by omega)
      · obtain ⟨v,mem,h⟩ := tail.high (by omega)
        exact ⟨v,List.mem_cons_of_mem _ mem,h⟩

theorem inside (h : Shape init rows w t) (k : Nat) (b : Slab) (row : rows[k]? = some b) :
    Tube (lowerTrace init rows w.out w.level) k b := by
  intro i hi a c ha hc _
  have ord := Array.all_eq_true.mp (h.ordered b (List.mem_of_getElem? row)) i hi
  simp only [Box.ordered, Bool.and_eq_true, decide_eq_true_eq] at ord
  simp only [lowerTrace, atRow row, Array.getElem?_eq_getElem hi, Option.getD_some]
  exact ⟨Int.le_refl _, Sample.eval_mono ha hc ord.1.1 ord.1.2 ord.2⟩

theorem passage (h : Shape init rows w 0) (late : 0 < w.late) :
    Passage (lowerTrace init rows w.out w.level) w.out w.level := by
  let j := rows.findIdx (above w.out w.level)
  have hj : j < rows.length := List.findIdx_lt_length_of_exists (h.high (by simpa))
  have endpoint (k : Nat) (hk : k < rows.length) :
      (lowerCurve init rows k w.out).eval 0 1 = (rows[k][w.out]?.getD default).lo.c := by
    rw [atRow (List.getElem?_eq_getElem hk)]
    simp [Curve.eval]
  refine ⟨Int.ofNat_nonneg _,?_,?_⟩
  · intro k le gap
    change (k : Int) ≤ j at le
    change (k : Int)+1 ≤ j
    by_cases eq : k = j
    · subst k
      have hit : above w.out w.level rows[j] = true := List.findIdx_getElem
      have low := gap 0 1 (by decide) (by decide) (by decide)
      simp only [above, decide_eq_true_eq] at hit
      simp [lowerTrace, endpoint j hj] at low
      omega
    · omega
  · intro k hit
    change (j : Int)+1 ≤ (k : Int)+1
    by_cases before : k < j
    · have low := List.not_of_lt_findIdx before
      simp only [above, decide_eq_false_iff_not] at low
      simp only [lowerTrace, endpoint k (Nat.lt_trans before hj)] at hit
      exact absurd hit low
    · omega
end Lower

theorem lower_sound {init : Ends} {rows : List Slab} {m : Margins} {w : Window}
    (ok : accepts m w init rows = true) :
    let x := lowerTrace init rows w.out w.level
    ODEstep rows m x ∧ Joined x ∧ Passage x w.out w.level ∧ AtKnot x 0 init := by
  simp only [accepts, Bool.and_eq_true, decide_eq_true_eq] at ok
  have h := Lower.shape ok.2
  refine ⟨inside_ok (Lower.inside h), ?_, Lower.passage h ok.1.1, ?_⟩
  · intro k i
    simp [lowerTrace, Curve.eval, h.join]
  · cases rows with
    | nil => simp [replay] at ok; omega
    | cons b bs =>
      have s := (replay_cons ok.2).1
      simp only [step, Bool.and_eq_true, beq_iff_eq] at s
      rw [s.1.1] at h ⊢
      intro i hi
      simp only [starts, Array.size_map] at hi
      simpa [starts, Curve.eval] using Lower.inside h 0 b rfl i hi 1 0 (by decide) (by decide) (by decide)
#print axioms lower_sound

namespace Eight

def witness (p : Case) (data : String) : Trace :=
  lowerTrace (initial p) (archive p data) 7 half

theorem checked_witness {p : Case} {lo hi : Int} {data : String}
    (ok : check p lo hi data = true) : Models p data (witness p data) := by
  have valid := ((Bool.and_eq_true _ _).mp ok).2
  unfold validate at valid
  unfold Models witness archive
  split at valid
  · contradiction
  · rename_i rows decoded
    rw [decoded]
    exact lower_sound (w := window p lo hi) valid
#print axioms checked_witness

end Eight
namespace Smooth

def witness (p : Case) (text : String) : Trace :=
  lowerTrace (initial p) (archive p text) 7 (U/2)

theorem checked_witness {p : Case} {lo hi : Int} {samples : Option Grid} {text : String}
    (ok : check p lo hi samples text = true) : Models p samples text (witness p text) := by
  have checked := ((Bool.and_eq_true _ _).mp ok).2
  unfold Models witness archive
  cases samples with
  | none => contradiction
  | some tab =>
    cases decoded : readLinear p text with
    | none => rw [decoded] at checked; contradiction
    | some rows =>
      rw [decoded] at checked
      have valid := ((Bool.and_eq_true _ _).mp checked).2
      obtain ⟨ode,j,pa,z⟩ := lower_sound (w := window p lo hi) valid
      exact ⟨fun _ eq => Option.some.inj eq ▸ ode,j,pa,z⟩
#print axioms checked_witness

end Smooth
end Delay
