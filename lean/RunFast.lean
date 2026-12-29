import Paths
namespace Delay.Smooth

def fast := Case.mk 8 200 "-+-+-+-+-+-+-+-+"
def fastData : String := include_str "../data/ekv_fast.txt"
theorem fast_table : check fast 506700 507950 samples fastData = true := by native_decide
#print axioms fast_table
theorem fast_delay (x : Trace) (h : Models fast samples fastData x) :
    Interval fast x 506700 507950 := checked_delay fast_table h
#print axioms fast_delay
end Delay.Smooth
