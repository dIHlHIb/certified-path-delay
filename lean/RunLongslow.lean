import Paths
namespace Delay.Smooth

def longslow := Case.mk 10 100 "+++-+++-+++-+-+-+-+-"
def longslowData : String := include_str "../data/ekv_longslow.txt"
theorem longslow_table : check longslow 614300 620400 samples longslowData = true := by native_decide
#print axioms longslow_table
theorem longslow_delay (x : Trace) (h : Models longslow samples longslowData x) :
    Interval longslow x 614300 620400 := checked_delay longslow_table h
#print axioms longslow_delay
end Delay.Smooth
