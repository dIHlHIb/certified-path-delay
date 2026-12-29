# Lean proof status for version 2

**The delay bounds are conditional.** Lean checks finite integer inequalities on the supplied data. Applying the results to the transistor equations still requires an analytic argument. In particular, the development does not construct a solution of either circuit.

## Main results

[Bounds.lean](lean/Bounds.lean) and [Results.lean](lean/Results.lean) state four instances of `Delay.Result`. One tick is 0.0001 ps. The table converts ticks to ps.

| Theorem | All delays | Supremum | Infimum | Minimum spread | Width / spread |
|---|---:|---:|---:|---:|---:|
| `Delay.square10` | [38.900, 49.2625] | [47.71, 49.2625] | [38.900, 39.56] | 8.150 | ≤ 829/652 < 1.272 |
| `Delay.square18` | [41.200, 58.550] | [51.93, 58.550] | [41.200, 42.93] | 9.000 | ≤ 347/180 < 1.928 |
| `Delay.inverters` | [48.56, 65.88] | [60.760, 65.88] | [48.56, 50.795] | 9.965 | ≤ 3464/1993 < 1.739 |
| `Delay.mixed` | [48.09, 68.71] | [61.43, 68.71] | [48.09, 51.74] | 9.690 | ≤ 2062/969 < 2.128 |

For example, the inverter witnesses have upper fast delay 50.795 and lower slow delay 60.760. The proof subtracts these endpoints and derives
`1993 × (65.88 − 48.56) ≤ 3464 × (supremum − infimum)`.
Lean proves the cross products and the strict integer comparisons with the displayed decimal limits. Reading them as ratios uses positive spread and ordinary ordered arithmetic.

The family of delays, its index type and the delay scale are arbitrary. The following are **hypotheses** of the family theorems.

* `Scale` gives order transitivity, monotone tick conversion, monotonicity of subtraction in the appropriate directions and of natural multiplication, and compatibility of subtraction and multiplication with ticks.
* `Extrema` gives a greatest lower bound and a least upper bound for the same family. Neither bound has to be attained. Lean does not construct the real numbers or prove completeness here.
* `Realizes` supplies a model trace for each member of the family and puts its delay between the rounded hit times on the specified grid, after subtracting 5 ps. Two members must also have traces for the named point cases. For the 0.18 fF box, each member needs a single cell for the whole trajectory. Identifying the family with all fixed threshold vectors and the witnesses with actual circuits is external.

## What the data proofs check

The `*_table` theorems are equalities to `true` with no trajectory hypotheses. They check the actual controls included at build time. Each `*_delay` theorem combines its table with a `Models` hypothesis. The endpoints agree with [square/delays.txt](square/delays.txt) and [smooth/delays.txt](smooth/delays.txt).

* **Square law.** [Fixed.lean](lean/Fixed.lean) reconstructs the controls from fifth differences by five cumulative sums. It uses integer determinant rows, squared positive parts, gate pieces cut at the hinges, chord padding and projected bounds for the adjacent pairs. It checks strict endpoint margins on both faces of every observation. The twelve [cases](lean/Cases.lean) have 41,029 rows. This is an independent calculation with unbounded integers. The C++ checker enumerates active sets and rounds individual current bounds to its own scale. No equivalence of the two programs is assumed or proved.
* **Smooth charge brackets.** [Charge.lean](lean/Charge.lean) checks the upper residual at all 60,001 knots and the lower residual wherever the lower endpoint is positive. At zero the lower bound relies on positivity of the charge. It range-reduces by powers of two and evaluates the odd powers through 39 with outward integer rounding and one upper tail unit. Python proposes charge values at those knots. Only the integer tests authorize their use. The evaluation interpolates charge and current bounds with the specified padding, uses the low tail below −1, rejects arguments above 2 and checks adjacent squares for junction roots.
* **Smooth circuit.** [Smooth.lean](lean/Smooth.lean) reads linear endpoints, constructs exact midpoint controls at scale 10¹⁴, and inserts the ramp and its one-sided rate. It stamps both directions of the charge derivatives, keeps the input column, includes the two extra states in the mixed path and bounds currents including gate subdivisions. It checks positive pivots over the whole slab before the faces. It uses tridiagonal elimination for eight states and descending Gauss–Jordan elimination for ten. A disjoint projected intersection makes a face empty. The checker represents this case by the pair (1, 1). Other faces require strictly positive signed slope margins. Six cases have 51,174 rows. The extra diagnostic extrema printed by C++ are outside the Lean statements.
* **Crossing.** A step must start at the preceding endpoints, with ordered controls. Output eight has upper controls strictly below half throughout every complete step before the lower time. Its lower endpoint is strictly above half at the upper time. The bounds suffice even with a retreat after first contact. No claim that the bounds are optimal on the mesh is needed.

## What the general proofs establish

* [Certificate.lean](lean/Certificate.lean) proves positivity of nontrivial nonnegative combinations of strict margins, propagation of containment through joined steps, and the first-passage bound by induction over an arbitrary accepted list. `separation` proves a uniform separation of at least one unit on the integer voltage scale at every rational position on the earlier steps.
* [Faces.lean](lean/Faces.lean) derives the escape implication from local hypotheses. Up to any proposed escape time, the closed feasible set has a last point by the assumed compactness property. At that point every inactive face stays feasible locally and every active face has positive slack derivative. Finite intersection gives a common right neighborhood. This contradicts maximality unless the proposed time itself is feasible. `Eight.ofFaces` and `Smooth.ofFaces` connect this argument to the two model predicates.
* [Arithmetic.lean](lean/Arithmetic.lean) proves rational enclosure for the smooth interval operations of addition, subtraction, positive integer division, multiplication and division by a strictly positive interval, including the signed rounding cases. These lemmas concern individual operations. Their composition through every device and elimination step remains outside the proof.
* `Eight.matrices` proves inverse and cancellation identities for the two fixed coupling values. [Consequences.lean](lean/Consequences.lean) proves containment of all eight Boolean half-box patterns in the five cells and, assuming the corresponding traces, the combined interval and both strict corner comparisons. [Cells.lean](lean/Cells.lean) extends the Boolean check to any fixed vector of sixteen thresholds in a totally ordered voltage domain with monotone constants. `Eight.fixedCell` selects a single containing cell. `Eight.wholeBox` uses this to derive the 0.18 fF family result given model traces for vectors in their cells. A driver at the midpoint can use either tag. The zero-coupling optimality argument is outside Lean.
* [Interface.lean](lean/Interface.lean) gives a consistent example for the general certificate theorem, a linear signal with its own slope test and hit at time 5. This supplies no transistor trajectory.
* [Witness.lean](lean/Witness.lean) constructs a trace from any accepted list by following its lower controls. [Witnesses.lean](lean/Witnesses.lean) applies it to all eighteen cases, one at a time. This shows that each `Models` hypothesis can hold. It supplies no transistor trajectory. The joint hypotheses of the family theorems are not witnessed.

## The analytic boundary

`Trace` has integer fields intended to represent floors and ceilings of observations at rational positions $b/(a+b)$ after scaling by $(a+b)^2$ and by $10^{12}$ for square law or $10^{14}$ for smooth. Its two hit fields are intended to bracket the first touch in mesh steps by rounding down and up. These interpretations must be supplied externally. The model predicates impose the following conditions.

1. `ODEstep` concerns only the archived slabs, each at its recorded index. For an ordered slab with an enclosed start and a successful margin computation, this condition is equivalent to containment at all rational positions whenever every computed endpoint margin is positive. One way to supply it is `LocalModel`, which assumes abstract slack and rate signs, closedness, compactness, local persistence and progress, the contact estimate and a link from simultaneous feasibility to `Tube`. Constructing these data for physical faces and extending the trace beyond the mesh are external obligations.
2. `Joined` equates endpoint readings across consecutive slabs. `AtKnot` supplies initial containment in the zero bands.
3. `Passage` assumes a nonnegative lower index. If that index is at least $k$ and all rational upper readings on step $k$ have the specified uniform gap below half, it is at least $k+1$. An endpoint floor strictly above half forces the upper index to be at most $k+1$. Connecting these implications to the actual first touch, including an isolated tangency, requires the external continuity and rounding argument.

The paper must still justify existence, uniqueness, continuation, the physical equations and wiring, the model-to-trace correspondence and the contact estimates. This includes the analytic extrema and chord bounds, logarithm tail, interpolation, charge differentiation, projections, and the interpretation of interval elimination as enclosing real velocities. Lean does not verify the implementation of the C++ or Python programs, simulations, calibration, historical claims or any other circuit.

## Replay and trust

A clean Lean 4.19.0 replay passed all 92,203 rows and the four mutation tests. The serial run took about 20 minutes. Runtime depends on the machine.

Run `LEAN=/path/to/lean sh check.sh` from the repository root with Lean 4.19.0, Python 3.9+ with `lzma`, and `cc`. No mathlib, downloads or C++ build are required for this replay. The driver builds serially in a fresh temporary directory, checks headers, table endpoints and total row counts, and compares dependency reports with [AXIOMS.txt](lean/AXIOMS.txt). It compiles the executable definitions in Certificate, Fixed, Charge and Smooth with `cc`.

[Mutations.lean](lean/Mutations.lean) checks the unmodified first rows of fine, box and long. It then collapses the first square band, the first smooth output, the first smooth strip and the first mixed internal node in separate tests. Each changed row must decode, preserve order, yield a complete set of face margins and fail strict positivity. These are executable regression tests.

The following are **all 19 direct uses of `native_decide`**.

| Module | Theorems |
|---|---|
| `Delay.Eight` in Cases | `fine_table`, `fast_table`, `slow_table`, `naiveF_table`, `naiveS_table`, `stressF_table`, `stressS_table`, `cell1_table`, `cell2_table`, `cell3_table`, `cell4_table`, `cell5_table` |
| `Delay.Smooth` in Paths | `brackets` |
| `Delay.Smooth` in the six Run files | `box_table`, `long_table`, `fast_table`, `slow_table`, `longfast_table`, `longslow_table` |

These proofs depend on `Lean.ofReduceBool`, hence on the Lean compiler and runtime and the C toolchain used here. The dependency passes to all eighteen `*_delay` theorems and their [`*_witness` theorems](lean/Witnesses.lean), `Eight.all18`, `Eight.wholeBox`, `Eight.beaten`, `Eight.spread10`, `Eight.spread18`, `square10`, `square18`, `inverters` and `mixed` under `Delay`. Other reported dependencies are limited to `propext`, `Classical.choice` and `Quot.sound`. The driver and decompressor are trusted for matching the included text to the archived data.
