import Charge
namespace Delay.Smooth

-- x/d denotes the scaled number, so its physical value is x/(d*U).
def Encloses (a : R) (x d : Int) : Prop :=
  0 < d ∧ a.1*d ≤ x ∧ x ≤ a.2*d

theorem addSound {a b : R} {x y d : Int} (ax : Encloses a x d) (by' : Encloses b y d) :
    Encloses (add a b) (x+y) d := by
  simp only [Encloses, add, Int.add_mul] at *
  omega
#print axioms addSound

theorem subSound {a b : R} {x y d : Int} (ax : Encloses a x d) (by' : Encloses b y d) :
    Encloses (sub a b) (x-y) d := by
  simp only [Encloses, sub, Int.sub_mul] at *
  omega
#print axioms subSound

theorem rounded (x : Int) {k : Int} (hk : 0 < k) :
    x/k*k ≤ x ∧ x ≤ up x k*k := by
  have h := Int.ediv_mul_le (-x) (Int.ne_of_gt hk)
  unfold up
  rw [Int.neg_mul]
  exact ⟨Int.ediv_mul_le x (Int.ne_of_gt hk),by omega⟩
#print axioms rounded

theorem divideSound {a : R} {x d k : Int} (ax : Encloses a x d) (hk : 0 < k) :
    Encloses (divide a k) x (k*d) := by
  have hd := Int.le_of_lt ax.1
  simp only [Encloses, divide, ← Int.mul_assoc]
  exact ⟨Int.mul_pos hk ax.1,
    Int.le_trans (Int.mul_le_mul_of_nonneg_right (rounded a.1 hk).1 hd) ax.2.1,
    Int.le_trans ax.2.2 (Int.mul_le_mul_of_nonneg_right (rounded a.2 hk).2 hd)⟩
#print axioms divideSound

theorem timesPoint {a : R} {x d : Int} (ax : Encloses a x d) (z : Int) :
    min (a.1*z) (a.2*z)*d ≤ x*z ∧ x*z ≤ max (a.1*z) (a.2*z)*d := by
  have hd := Int.le_of_lt ax.1
  by_cases hz : 0 ≤ z
  · have h1 := Int.mul_le_mul_of_nonneg_right ax.2.1 hz
    have h2 := Int.mul_le_mul_of_nonneg_right ax.2.2 hz
    rw [Int.mul_right_comm a.1 d z] at h1
    rw [Int.mul_right_comm a.2 d z] at h2
    exact ⟨Int.le_trans (Int.mul_le_mul_of_nonneg_right (by omega) hd) h1,
      Int.le_trans h2 (Int.mul_le_mul_of_nonneg_right (by omega) hd)⟩
  · have h1 := Int.mul_le_mul_of_nonpos_right ax.2.2 (show z ≤ 0 by omega)
    have h2 := Int.mul_le_mul_of_nonpos_right ax.2.1 (show z ≤ 0 by omega)
    rw [Int.mul_right_comm a.2 d z] at h1
    rw [Int.mul_right_comm a.1 d z] at h2
    exact ⟨Int.le_trans (Int.mul_le_mul_of_nonneg_right (by omega) hd) h1,
      Int.le_trans h2 (Int.mul_le_mul_of_nonneg_right (by omega) hd)⟩
#print axioms timesPoint

theorem mulSound {a b : R} {x y d e : Int} (ax : Encloses a x d) (by' : Encloses b y e) :
    Encloses (mul a b) (x*y) (U*(d*e)) := by
  have hu : 0 < U := by decide
  have hd := Int.le_of_lt ax.1
  have he := Int.le_of_lt by'.1
  unfold mul
  split
  · rename_i z
    simp only [Bool.or_eq_true, beq_iff_eq] at z
    have h : x*y = 0 := by
      rcases z with rfl | rfl
      · simp [Encloses,zero,pin] at ax
        rw [show x = 0 by omega, Int.zero_mul]
      · simp [Encloses,zero,pin] at by'
        rw [show y = 0 by omega, Int.mul_zero]
    rw [h]
    exact ⟨Int.mul_pos hu (Int.mul_pos ax.1 by'.1),by simp [zero,pin],by simp [zero,pin]⟩
  · apply divideSound (a := (min (min (a.1*b.1) (a.1*b.2)) (min (a.2*b.1) (a.2*b.2)),
                              max (max (a.1*b.1) (a.1*b.2)) (max (a.2*b.1) (a.2*b.2)))) _ hu
    have l := timesPoint by' a.1
    have r := timesPoint by' a.2
    rw [Int.mul_comm b.1, Int.mul_comm b.2, Int.mul_comm y] at l r
    have p := timesPoint ax y
    simp only [Encloses, Int.mul_comm d e, ← Int.mul_assoc]
    refine ⟨Int.mul_pos by'.1 ax.1, Int.le_trans (Int.mul_le_mul_of_nonneg_right ?_ hd) p.1,
      Int.le_trans p.2 (Int.mul_le_mul_of_nonneg_right ?_ hd)⟩
    · rw [Int.le_min]; constructor
      · exact Int.le_trans (Int.mul_le_mul_of_nonneg_right (by omega) he) l.1
      · exact Int.le_trans (Int.mul_le_mul_of_nonneg_right (by omega) he) r.1
    · rw [Int.max_le]; constructor
      · exact Int.le_trans l.2 (Int.mul_le_mul_of_nonneg_right (by omega) he)
      · exact Int.le_trans r.2 (Int.mul_le_mul_of_nonneg_right (by omega) he)
#print axioms mulSound

-- The sign of the numerator selects the endpoint of the positive
-- denominator. Use the lower-bound result on the negative for the upper.
theorem lowRatio {b : R} {y e : Int} (by' : Encloses b y e) (pos : 0 < b.1)
    (a : Int) (k : Int) (choice : (a ≤ 0 ∧ k = b.1) ∨ (0 ≤ a ∧ k = b.2)) :
    (a*U/k)*y ≤ a*U*e := by
  have hu : 0 ≤ U := by decide
  have yl := Int.mul_pos pos by'.1
  have upper : 0 < b.2 := by
    by_cases h : 0 < b.2
    · exact h
    · have := Int.mul_nonpos_of_nonpos_of_nonneg (Int.not_lt.mp h) (Int.le_of_lt by'.1)
      have := by'.2
      omega
  have hk : 0 < k := by omega
  have h := Int.mul_le_mul_of_nonneg_right (rounded (a*U) hk).1 (Int.le_of_lt by'.1)
  rw [Int.mul_assoc (a*U/k) k] at h
  apply Int.le_trans _ h
  rcases choice with ⟨ha,rfl⟩ | ⟨ha,rfl⟩
  · apply Int.mul_le_mul_of_nonpos_left _ by'.2.1
    apply Int.ediv_le_of_le_mul pos
    rw [Int.zero_mul]
    exact Int.mul_nonpos_of_nonpos_of_nonneg ha hu
  · apply Int.mul_le_mul_of_nonneg_left by'.2.2
    apply (Int.le_ediv_iff_mul_le upper).mpr
    rw [Int.zero_mul]
    exact Int.mul_nonneg ha hu
#print axioms lowRatio

theorem ratioSound {a b : R} {x y d e : Int} (ax : Encloses a x d) (by' : Encloses b y e)
    (pos : 0 < b.1) : Encloses (ratio a b) (x*U*e) (y*d) := by
  have hy := Int.lt_of_lt_of_le (Int.mul_pos pos by'.1) by'.2.1
  have hu : 0 ≤ U := by decide
  have l := lowRatio by' pos a.1 (if a.1 < 0 then b.1 else b.2) (by split <;> omega)
  have h := lowRatio by' pos (-a.2) (if a.2 < 0 then b.2 else b.1) (by split <;> omega)
  rw [Int.neg_mul, Int.neg_mul] at h
  have l' := Int.mul_le_mul_of_nonneg_right l (Int.le_of_lt ax.1)
  have h' := Int.mul_le_mul_of_nonneg_right (Int.neg_le_neg h) (Int.le_of_lt ax.1)
  rw [Int.neg_neg, ← Int.neg_mul, Int.mul_assoc _ y d, Int.mul_right_comm _ e d,
      Int.mul_right_comm _ U d] at h'
  rw [Int.mul_assoc _ y d, Int.mul_right_comm _ e d, Int.mul_right_comm _ U d] at l'
  exact ⟨Int.mul_pos hy ax.1,
    Int.le_trans l' (Int.mul_le_mul_of_nonneg_right
      (Int.mul_le_mul_of_nonneg_right ax.2.1 hu) (Int.le_of_lt by'.1)),
    Int.le_trans (Int.mul_le_mul_of_nonneg_right
      (Int.mul_le_mul_of_nonneg_right ax.2.2 hu) (Int.le_of_lt by'.1)) h'⟩
#print axioms ratioSound
end Delay.Smooth
