import Paths
namespace Delay.Smooth

def long := Case.mk 10 100 "********************"
def longData : String := include_str "../data/ekv_long.txt"
theorem long_table : check long 480900 687100 samples longData = true := by native_decide
#print axioms long_table
theorem long_delay (x : Trace) (h : Models long samples longData x) :
    Interval long x 480900 687100 := checked_delay long_table h
#print axioms long_delay
end Delay.Smooth
