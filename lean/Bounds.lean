import Consequences
import Faces

namespace Delay
variable {D A : Type} [LE D] [Sub D]

-- One tick is 10^(-4) ps. These are the order and arithmetic laws used
-- for actual delays. Keeping D abstract avoids any assumption of attainment.
structure Scale (D : Type) [LE D] [Sub D] where
  tick : Int → D
  times : Nat → D → D
  trans : ∀ {x y z : D}, x ≤ y → y ≤ z → x ≤ z
  mono : ∀ {i j : Int}, i ≤ j → tick i ≤ tick j
  subMono : ∀ {a b c d : D}, a ≤ b → d ≤ c → a-c ≤ b-d
  subTick : ∀ i j, tick i - tick j = tick (i-j)
  mulMono : ∀ k {x y : D}, x ≤ y → times k x ≤ times k y
  mulTick : ∀ k i, times k (tick i) = tick ((k:Int)*i)

-- Greatest lower and least upper bounds of the same family.
structure Extrema (delay : A → D) (best worst : D) : Prop where
  upper : ∀ a, delay a ≤ worst
  least : ∀ y, (∀ a, delay a ≤ y) → worst ≤ y
  lower : ∀ a, best ≤ delay a
  greatest : ∀ y, (∀ a, y ≤ delay a) → y ≤ best

def Realizes (s : Scale D) (v : D) (rate : Int) (model : Trace → Prop) : Prop :=
  ∃ x, model x ∧ s.tick (x.hitLo * (10000/rate) - 50000) ≤ v ∧
    v ≤ s.tick (x.hitHi * (10000/rate) - 50000)

structure Result (s : Scale D) (delay : A → D) (best worst : D)
    (lo hi fastHi slowLo spread : Int) (num den limit : Nat) : Prop where
  allDelays : ∀ a, s.tick lo ≤ delay a ∧ delay a ≤ s.tick hi
  worstBounds : s.tick slowLo ≤ worst ∧ worst ≤ s.tick hi
  bestBounds : s.tick lo ≤ best ∧ best ≤ s.tick fastHi
  gap : s.tick spread ≤ worst-best
  ratio : s.times den (s.tick hi - s.tick lo) ≤ s.times num (worst-best)
  strictLimit : num*1000 < den*limit

variable (s : Scale D) (delay : A → D) (best worst : D)
    (ext : Extrema delay best worst) (f g : A)

theorem combine (lo hi fastHi slowLo spread : Int) (num den limit : Nat)
    (outer : ∀ a, s.tick lo ≤ delay a ∧ delay a ≤ s.tick hi)
    (early : delay f ≤ s.tick fastHi) (late : s.tick slowLo ≤ delay g)
    (sep : slowLo-fastHi = spread)
    (ratio : (den:Int)*(hi-lo) ≤ (num:Int)*spread)
    (strict : num*1000 < den*limit)
    (bounds : Extrema delay best worst) :
    Result s delay best worst lo hi fastHi slowLo spread num den limit := by
  have l := s.trans (bounds.lower f) early
  have h := s.trans late (bounds.upper g)
  have gap := s.subMono h l
  rw [s.subTick, sep] at gap
  refine ⟨outer,⟨h,bounds.least _ (fun a => (outer a).2)⟩,
    ⟨bounds.greatest _ (fun a => (outer a).1),l⟩,gap,?_,strict⟩
  apply s.trans _ (s.mulMono num gap)
  rw [s.subTick, s.mulTick, s.mulTick]
  exact s.mono ratio
#print axioms combine

theorem readBounds {v : D} {rate lo hi : Int} {model : Trace → Prop}
    (obs : Realizes s v rate model)
    (hit : ∀ x, model x → lo ≤ x.hitLo*(10000/rate)-50000 ∧
      x.hitHi*(10000/rate)-50000 ≤ hi) :
    s.tick lo ≤ v ∧ v ≤ s.tick hi := by
  obtain ⟨x,h,a,b⟩ := obs
  exact ⟨s.trans (s.mono (hit x h).1) a, s.trans b (s.mono (hit x h).2)⟩
#print axioms readBounds

include ext

theorem square10
    (outer : ∀ a, Realizes s (delay a) 80 (Eight.Models Eight.fine Eight.fineData))
    (early : Realizes s (delay f) 100 (Eight.Models Eight.fast Eight.fastData))
    (late : Realizes s (delay g) 100 (Eight.Models Eight.slow Eight.slowData)) :
    Result s delay best worst 389000 492625 395600 477100 81500 829 652 1272 := by
  refine combine s delay best worst f g 389000 492625 395600 477100 81500 829 652 1272
    ?_ ?_ ?_ (by decide) (by decide) (by decide) ext
  · intro a
    apply readBounds s (outer a)
    intro x h
    have hit := Eight.fine_delay x h
    simp only [Eight.Interval, Eight.fine, Eight.problem] at hit
    omega
  · refine (readBounds s (lo := 395400) early ?_).2
    intro x h
    have hit := Eight.fast_delay x h
    simp only [Eight.Interval, Eight.fast, Eight.problem] at hit
    omega
  · refine (readBounds s (hi := 477200) late ?_).1
    intro x h
    have hit := Eight.slow_delay x h
    simp only [Eight.Interval, Eight.slow, Eight.problem] at hit
    omega
#print axioms square10

theorem square18
    (outer : ∀ a, ∃ u v w, Realizes s (delay a) 40 (Eight.Models (Eight.selectCell u v w) (Eight.selectCellData u v w)))
    (early : Realizes s (delay f) 100 (Eight.Models Eight.stressF Eight.stressFData))
    (late : Realizes s (delay g) 100 (Eight.Models Eight.stressS Eight.stressSData)) :
    Result s delay best worst 412000 585500 429300 519300 90000 347 180 1928 := by
  refine combine s delay best worst f g 412000 585500 429300 519300 90000 347 180 1928
    ?_ ?_ ?_ (by decide) (by decide) (by decide) ext
  · intro a
    obtain ⟨u,v,w,obs⟩ := outer a
    apply readBounds s obs
    intro x h
    have hit := Eight.all18 u v w x h
    omega
  · refine (readBounds s (lo := 429200) early ?_).2
    intro x h
    have hit := Eight.stressF_delay x h
    simp only [Eight.Interval, Eight.stressF, Eight.problem] at hit
    omega
  · refine (readBounds s (hi := 519500) late ?_).1
    intro x h
    have hit := Eight.stressS_delay x h
    simp only [Eight.Interval, Eight.stressS, Eight.problem] at hit
    omega
#print axioms square18
end Delay
