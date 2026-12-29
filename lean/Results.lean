import Bounds
import RunBox
import RunFast
import RunSlow
import RunLong
import RunLongfast
import RunLongslow

namespace Delay
variable {D A : Type} [LE D] [Sub D]
variable (s : Scale D) (delay : A → D) (best worst : D)
    (ext : Extrema delay best worst) (f g : A)
include ext

theorem inverters
    (outer : ∀ a, Realizes s (delay a) 100 (Smooth.Models Smooth.box Smooth.samples Smooth.boxData))
    (early : Realizes s (delay f) 200 (Smooth.Models Smooth.fast Smooth.samples Smooth.fastData))
    (late : Realizes s (delay g) 200 (Smooth.Models Smooth.slow Smooth.samples Smooth.slowData)) :
    Result s delay best worst 485600 658800 507950 607600 99650 3464 1993 1739 := by
  refine combine s delay best worst f g 485600 658800 507950 607600 99650 3464 1993 1739
    ?_ ?_ ?_ (by decide) (by decide) (by decide) ext
  · intro a
    apply readBounds s (outer a)
    intro x h
    have hit := Smooth.box_delay x h
    simp only [Smooth.Interval, Smooth.box] at hit
    omega
  · refine (readBounds s (lo := 506700) early ?_).2
    intro x h
    have hit := Smooth.fast_delay x h
    simp only [Smooth.Interval, Smooth.fast] at hit
    omega
  · refine (readBounds s (hi := 608900) late ?_).1
    intro x h
    have hit := Smooth.slow_delay x h
    simp only [Smooth.Interval, Smooth.slow] at hit
    omega
#print axioms inverters

theorem mixed
    (outer : ∀ a, Realizes s (delay a) 100 (Smooth.Models Smooth.long Smooth.samples Smooth.longData))
    (early : Realizes s (delay f) 100 (Smooth.Models Smooth.longfast Smooth.samples Smooth.longfastData))
    (late : Realizes s (delay g) 100 (Smooth.Models Smooth.longslow Smooth.samples Smooth.longslowData)) :
    Result s delay best worst 480900 687100 517400 614300 96900 2062 969 2128 := by
  refine combine s delay best worst f g 480900 687100 517400 614300 96900 2062 969 2128
    ?_ ?_ ?_ (by decide) (by decide) (by decide) ext
  · intro a
    apply readBounds s (outer a)
    intro x h
    have hit := Smooth.long_delay x h
    simp only [Smooth.Interval, Smooth.long] at hit
    omega
  · refine (readBounds s (lo := 511800) early ?_).2
    intro x h
    have hit := Smooth.longfast_delay x h
    simp only [Smooth.Interval, Smooth.longfast] at hit
    omega
  · refine (readBounds s (hi := 620400) late ?_).1
    intro x h
    have hit := Smooth.longslow_delay x h
    simp only [Smooth.Interval, Smooth.longslow] at hit
    omega
#print axioms mixed
end Delay
