import Paths
namespace Delay.Smooth

def slow := Case.mk 8 200 "+++-+-+-+-+-+-+-"
def slowData : String := include_str "../data/ekv_slow.txt"
theorem slow_table : check slow 607600 608900 samples slowData = true := by native_decide
#print axioms slow_table
theorem slow_delay (x : Trace) (h : Models slow samples slowData x) :
    Interval slow x 607600 608900 := checked_delay slow_table h
#print axioms slow_delay
end Delay.Smooth
