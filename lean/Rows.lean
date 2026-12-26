import Fixed
namespace Delay.Eight

-- Keep each row conversion small.
theorem checkRow0 : rowOK 10 0 = true ∧ rowOK 18 0 = true := by decide +kernel
theorem checkRow1 : rowOK 10 1 = true ∧ rowOK 18 1 = true := by decide +kernel
theorem checkRow2 : rowOK 10 2 = true ∧ rowOK 18 2 = true := by decide +kernel
theorem checkRow3 : rowOK 10 3 = true ∧ rowOK 18 3 = true := by decide +kernel
end Delay.Eight
