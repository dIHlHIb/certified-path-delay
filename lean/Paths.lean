import Smooth
namespace Delay.Smooth

def hints : String := include_str "../data/knots.txt"
def samples := grid hints

theorem brackets : samples.isSome = true := by native_decide
#print axioms brackets
end Delay.Smooth
