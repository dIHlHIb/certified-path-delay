import Cases
namespace Delay.Eight

-- Classify each of the first three drivers by a closed half of its
-- interval. Either tag is legal at the midpoint. All other axes are full.
def select {α : Type} (a b c : Bool) (one two three four five : α) : α :=
  if a then (if b then (if c then five else four) else three)
  else if b then two else one

def selectCell (a b c : Bool) : Case := select a b c cell1 cell2 cell3 cell4 cell5

def selectCellData (a b c : Bool) : String :=
  select a b c cell1Data cell2Data cell3Data cell4Data cell5Data

def contains (outer inner : Edge) : Bool := outer.1 ≤ inner.1 && inner.2 ≤ outer.2

def covers (a b c : Bool) : Bool :=
  let p := selectCell a b c
  let q := problem 18 40 [a,b,c]
  (List.range 8).all fun i =>
    contains p.params[i]!.a q.params[i]!.a && contains p.params[i]!.b q.params[i]!.b

theorem cover : ∀ a b c : Bool, covers a b c = true := by decide +kernel
#print axioms cover

-- Delay bounds in ten-thousandths of a ps for the five-cell union.
theorem all18 (a b c : Bool) (x : Trace) (h : Models (selectCell a b c) (selectCellData a b c) x) :
    (412000+50000)*40 ≤ x.hitLo*10000 ∧ x.hitHi*10000 ≤ (585500+50000)*40 := by
  unfold selectCell selectCellData select at h
  split at h
  · split at h
    · split at h
      · have hx := cell5_delay x h
        simp only [Interval, cell5, problem] at hx
        omega
      · have hx := cell4_delay x h
        simp only [Interval, cell4, problem] at hx
        omega
    · have hx := cell3_delay x h
      simp only [Interval, cell3, problem] at hx
      omega
  · split at h
    · have hx := cell2_delay x h
      simp only [Interval, cell2, problem] at hx
      omega
    · have hx := cell1_delay x h
      simp only [Interval, cell1, problem] at hx
      omega
#print axioms all18

-- The four traces use different grids (100 vs 40 ticks per ps).
theorem beaten (f s u v : Trace) (hf : Models fast fastData f) (hs : Models slow slowData s)
    (hu : Models naiveF naiveFData u) (hv : Models naiveS naiveSData v) :
    f.hitHi*40 < u.hitLo*100 ∧ f.hitHi*40 < v.hitLo*100 ∧
    u.hitHi*100 < s.hitLo*40 ∧ v.hitHi*100 < s.hitLo*40 := by
  have a := fast_delay f hf
  have b := slow_delay s hs
  have c := naiveF_delay u hu
  have d := naiveS_delay v hv
  simp only [Interval, fast, slow, naiveF, naiveS, problem] at a b c d
  omega
#print axioms beaten

-- Both witness grids have 100 ticks/ps. Bounds use the closest ends.
theorem spread10 (f s : Trace) (hf : Models fast fastData f) (hs : Models slow slowData s) :
    4771 ≤ s.hitLo-500 ∧ 815 ≤ s.hitLo-f.hitHi ∧
    652*(492625-389000) ≤ 829*100*(s.hitLo-f.hitHi) ∧ 829*1000 < 1272*652 := by
  have a := fast_delay f hf
  have b := slow_delay s hs
  simp only [Interval, fast, slow, problem] at a b
  omega
#print axioms spread10

theorem spread18 (f s : Trace) (hf : Models stressF stressFData f) (hs : Models stressS stressSData s) :
    5193 ≤ s.hitLo-500 ∧ 900 ≤ s.hitLo-f.hitHi ∧
    180*(585500-412000) ≤ 347*100*(s.hitLo-f.hitHi) ∧ 347*1000 < 1928*180 := by
  have a := stressF_delay f hf
  have b := stressS_delay s hs
  simp only [Interval, stressF, stressS, problem] at a b
  omega
#print axioms spread18
end Delay.Eight
