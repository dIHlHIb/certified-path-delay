import Paths
namespace Delay.Smooth

def longfast := Case.mk 10 100 "-+-+---+---+-+-+-+-+"
def longfastData : String := include_str "../data/ekv_longfast.txt"
theorem longfast_table : check longfast 511800 517400 samples longfastData = true := by native_decide
#print axioms longfast_table
theorem longfast_delay (x : Trace) (h : Models longfast samples longfastData x) :
    Interval longfast x 511800 517400 := checked_delay longfast_table h
#print axioms longfast_delay
end Delay.Smooth
