import Witness
import Results

namespace Delay
namespace Eight

theorem fine_witness : Models fine fineData (witness fine fineData) :=
  checked_witness fine_table
#print axioms fine_witness

theorem fast_witness : Models fast fastData (witness fast fastData) :=
  checked_witness fast_table
#print axioms fast_witness

theorem slow_witness : Models slow slowData (witness slow slowData) :=
  checked_witness slow_table
#print axioms slow_witness

theorem naiveF_witness : Models naiveF naiveFData (witness naiveF naiveFData) :=
  checked_witness naiveF_table
#print axioms naiveF_witness

theorem naiveS_witness : Models naiveS naiveSData (witness naiveS naiveSData) :=
  checked_witness naiveS_table
#print axioms naiveS_witness

theorem stressF_witness : Models stressF stressFData (witness stressF stressFData) :=
  checked_witness stressF_table
#print axioms stressF_witness

theorem stressS_witness : Models stressS stressSData (witness stressS stressSData) :=
  checked_witness stressS_table
#print axioms stressS_witness

theorem cell1_witness : Models cell1 cell1Data (witness cell1 cell1Data) :=
  checked_witness cell1_table
#print axioms cell1_witness

theorem cell2_witness : Models cell2 cell2Data (witness cell2 cell2Data) :=
  checked_witness cell2_table
#print axioms cell2_witness

theorem cell3_witness : Models cell3 cell3Data (witness cell3 cell3Data) :=
  checked_witness cell3_table
#print axioms cell3_witness

theorem cell4_witness : Models cell4 cell4Data (witness cell4 cell4Data) :=
  checked_witness cell4_table
#print axioms cell4_witness

theorem cell5_witness : Models cell5 cell5Data (witness cell5 cell5Data) :=
  checked_witness cell5_table
#print axioms cell5_witness

end Eight
namespace Smooth

theorem box_witness : Models box samples boxData (witness box boxData) :=
  checked_witness box_table
#print axioms box_witness

theorem long_witness : Models long samples longData (witness long longData) :=
  checked_witness long_table
#print axioms long_witness

theorem fast_witness : Models fast samples fastData (witness fast fastData) :=
  checked_witness fast_table
#print axioms fast_witness

theorem slow_witness : Models slow samples slowData (witness slow slowData) :=
  checked_witness slow_table
#print axioms slow_witness

theorem longfast_witness : Models longfast samples longfastData (witness longfast longfastData) :=
  checked_witness longfast_table
#print axioms longfast_witness

theorem longslow_witness : Models longslow samples longslowData (witness longslow longslowData) :=
  checked_witness longslow_table
#print axioms longslow_witness

end Smooth
end Delay
