import Cases
import Paths

namespace Delay.Tests

-- Preserve the row width and voltage order. Require a decoded row and
-- a complete list of margins before recording success or failure.
def change (s : String) (offset width : Nat) : String :=
  let words := s.trim.splitOn " "
  String.intercalate " " (words.take offset ++ List.replicate width "0" ++
    words.drop (offset+width))

def slopes (m : Margins) (init : Ends) (rows : Option (List Slab)) : Option Bool := do
  let [b] ← rows | none
  guard (starts b == init && b.all Box.ordered)
  let es ← m 0 b
  guard (es.length == 2*b.size)
  return es.all strict

def fineRow : String := include_str "../data/fine.row"
def boxRow : String := include_str "../data/box.row"
def longRow : String := include_str "../data/long.row"

def probes : Option (List Bool) := do
  let tab ← Smooth.samples
  let fine := Eight.fine
  let square := fun n => slopes (Eight.slab fine) (Eight.initial fine)
    (readRows (Eight.initial fine) (change fineRow 0 n) true)
  let smooth := fun p text offset n => slopes (Smooth.slab p tab) (Smooth.initial p)
    (Smooth.readLinear p (change text offset n))
  let box := Smooth.Case.mk 8 100 "****************"
  let mixed := Smooth.Case.mk 10 100 "********************"
  return [← square 0, ← square 4, ← smooth box boxRow 0 0,
    ← smooth box boxRow 0 2, ← smooth box boxRow 16 2,
    ← smooth mixed longRow 0 0, ← smooth mixed longRow 16 2]

#eval probes
end Delay.Tests
