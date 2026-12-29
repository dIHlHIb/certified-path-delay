import Fixed
namespace Delay.Eight
-- Fifth differences from data/*.xz. Each table is a large finite native check.

def fine := problem 10 80 []
def fineData : String := include_str "../data/fine.txt"
theorem fine_table : check fine 389000 492625 fineData = true := by native_decide
#print axioms fine_table
theorem fine_delay (x : Trace) (model : Models fine fineData x) : Interval fine x 389000 492625 :=
  checked_delay fine_table model
#print axioms fine_delay

def fast := problem 10 100 [] (some (low,low))
def fastData : String := include_str "../data/fast.txt"
theorem fast_table : check fast 395400 395600 fastData = true := by native_decide
#print axioms fast_table
theorem fast_delay (x : Trace) (model : Models fast fastData x) : Interval fast x 395400 395600 :=
  checked_delay fast_table model
#print axioms fast_delay

def slow := problem 10 100 [] (some (high,high))
def slowData : String := include_str "../data/slow.txt"
theorem slow_table : check slow 477100 477200 slowData = true := by native_decide
#print axioms slow_table
theorem slow_delay (x : Trace) (model : Models slow slowData x) : Interval slow x 477100 477200 :=
  checked_delay slow_table model
#print axioms slow_delay

def naiveF := problem 10 40 [] (some (low,high))
def naiveFData : String := include_str "../data/naiveF.txt"
theorem naiveF_table : check naiveF 396500 397000 naiveFData = true := by native_decide
#print axioms naiveF_table
theorem naiveF_delay (x : Trace) (model : Models naiveF naiveFData x) : Interval naiveF x 396500 397000 :=
  checked_delay naiveF_table model
#print axioms naiveF_delay

def naiveS := problem 10 40 [] (some (high,low))
def naiveSData : String := include_str "../data/naiveS.txt"
theorem naiveS_table : check naiveS 475250 475750 naiveSData = true := by native_decide
#print axioms naiveS_table
theorem naiveS_delay (x : Trace) (model : Models naiveS naiveSData x) : Interval naiveS x 475250 475750 :=
  checked_delay naiveS_table model
#print axioms naiveS_delay

def stressF := problem 18 100 [] (some (low,low))
def stressFData : String := include_str "../data/stressF.txt"
theorem stressF_table : check stressF 429200 429300 stressFData = true := by native_decide
#print axioms stressF_table
theorem stressF_delay (x : Trace) (model : Models stressF stressFData x) : Interval stressF x 429200 429300 :=
  checked_delay stressF_table model
#print axioms stressF_delay

def stressS := problem 18 100 [] (some (high,high))
def stressSData : String := include_str "../data/stressS.txt"
theorem stressS_table : check stressS 519300 519500 stressSData = true := by native_decide
#print axioms stressS_table
theorem stressS_delay (x : Trace) (model : Models stressS stressSData x) : Interval stressS x 519300 519500 :=
  checked_delay stressS_table model
#print axioms stressS_delay

def cell1 := problem 18 40 [false,false]
def cell1Data : String := include_str "../data/cell1.txt"
theorem cell1_table : check cell1 412000 576000 cell1Data = true := by native_decide
#print axioms cell1_table
theorem cell1_delay (x : Trace) (model : Models cell1 cell1Data x) : Interval cell1 x 412000 576000 :=
  checked_delay cell1_table model
#print axioms cell1_delay

def cell2 := problem 18 40 [false,true]
def cell2Data : String := include_str "../data/cell2.txt"
theorem cell2_table : check cell2 417000 585500 cell2Data = true := by native_decide
#print axioms cell2_table
theorem cell2_delay (x : Trace) (model : Models cell2 cell2Data x) : Interval cell2 x 417000 585500 :=
  checked_delay cell2_table model
#print axioms cell2_delay

def cell3 := problem 18 40 [true,false]
def cell3Data : String := include_str "../data/cell3.txt"
theorem cell3_table : check cell3 416250 582500 cell3Data = true := by native_decide
#print axioms cell3_table
theorem cell3_delay (x : Trace) (model : Models cell3 cell3Data x) : Interval cell3 x 416250 582500 :=
  checked_delay cell3_table model
#print axioms cell3_delay

def cell4 := problem 18 40 [true,true,false]
def cell4Data : String := include_str "../data/cell4.txt"
theorem cell4_table : check cell4 422750 571500 cell4Data = true := by native_decide
#print axioms cell4_table
theorem cell4_delay (x : Trace) (model : Models cell4 cell4Data x) : Interval cell4 x 422750 571500 :=
  checked_delay cell4_table model
#print axioms cell4_delay

def cell5 := problem 18 40 [true,true,true]
def cell5Data : String := include_str "../data/cell5.txt"
theorem cell5_table : check cell5 427500 579750 cell5Data = true := by native_decide
#print axioms cell5_table
theorem cell5_delay (x : Trace) (model : Models cell5 cell5Data x) : Interval cell5 x 427500 579750 :=
  checked_delay cell5_table model
#print axioms cell5_delay

end Delay.Eight
