import Rows
namespace Delay.Eight

-- Keep each row conversion small.
theorem checkRow4 : rowOK 10 4 = true ∧ rowOK 18 4 = true := by decide +kernel
theorem checkRow5 : rowOK 10 5 = true ∧ rowOK 18 5 = true := by decide +kernel
theorem checkRow6 : rowOK 10 6 = true ∧ rowOK 18 6 = true := by decide +kernel
theorem checkRow7 : rowOK 10 7 = true ∧ rowOK 18 7 = true := by decide +kernel

theorem matrices : [10,18].all (fun c => (List.range 8).all (rowOK c)) = true := by
  rw [show List.range 8 = [0,1,2,3,4,5,6,7] by decide]
  simp only [List.all_cons, List.all_nil, Bool.and_eq_true, and_true]
  exact ⟨⟨checkRow0.1,checkRow1.1,checkRow2.1,checkRow3.1,checkRow4.1,checkRow5.1,checkRow6.1,checkRow7.1⟩,
    ⟨checkRow0.2,checkRow1.2,checkRow2.2,checkRow3.2,checkRow4.2,checkRow5.2,checkRow6.2,checkRow7.2⟩⟩
#print axioms matrices
end Delay.Eight
