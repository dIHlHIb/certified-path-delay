import Paths
namespace Delay.Smooth

def box := Case.mk 8 100 "****************"
def boxData : String := include_str "../data/ekv_box.txt"
theorem box_table : check box 485600 658800 samples boxData = true := by native_decide
#print axioms box_table
theorem box_delay (x : Trace) (h : Models box samples boxData x) :
    Interval box x 485600 658800 := checked_delay box_table h
#print axioms box_delay
end Delay.Smooth
