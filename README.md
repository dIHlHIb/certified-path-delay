# certified-path-delay

How long can a signal take to pass through eight inverters when each transistor switches at a slightly different voltage? Use this benchmark to check whether a timing tool's delay range covers the **first** time the output reaches half the supply voltage. The example uses a simple square-law transistor model for research, not production design.

## What was already known

[Nonlinear MOS waveform bounds](https://www-vlsi.stanford.edu/people/alum/pdf/8401_Horowitz_TimingModels.pdf), [monotone waveform relaxation](https://epubs.siam.org/doi/10.1137/S0036142998348765), [coupled timing windows](https://www.cs.york.ac.uk/rts/docs/SIGDA-Compendium-1994-2004/papers/2000/dac00/pdffiles/16_3.pdf) and [first-order statistical timing](https://research.ibm.com/publications/first-order-incremental-block-based-statistical-timing-analysis) have long histories. [COHO](https://www.cecs.uci.edu/~papers/aspdac08/pdf/p410_5A-3.pdf) already uses face projections for circuits. [Lifted interval methods](https://arxiv.org/abs/2509.19472) add auxiliary states and refine their ranges.

The [six-page paper](paper.pdf) puts these methods in context. The contribution here is the particular path, the checkable delay guarantees and the counterexample to carrying the uncoupled corner rule over to this coupled system. We found no prior proof of these specific numbers. We make no general priority or speed claim.

## Reproduce the results

From this directory, use Python 3.9 or later with the standard library including `lzma`.

```sh
python3 -B verify.py
```

This command reads the twelve proof files, verifies 41,029 continuous time steps and prints the intervals below. It checks [the full table](delays.txt) **after** deriving the endpoints. One test run took about 40 seconds. No installation, network access, compiler or numerical simulator is needed.

| Coupling per link | Boxes | All delays (ps) | Worst delay (ps) | Minimum proven spread (ps) | Width / true spread |
|---|---:|---:|---:|---:|---:|
| 0.10 fF | 1 | [38.900, 49.2625] | [47.71, 49.2625] | 8.15 | ≤ 829/652 < 1.272 |
| 0.18 fF | 5 | [41.200, 58.550] | [51.93, 58.550] | 9.00 | ≤ 347/180 < 1.928 |

Each stage has 1 fF total diagonal capacitance. The 1 V input rises linearly in 10 ps and holds. Delay is the first time the eighth output reaches 0.5 V, minus 5 ps. Each threshold magnitude is independently chosen from 0.35 V ± 30 mV and stays fixed. Worst means supremum. Spread means supremum minus infimum over that full box.

At zero coupling, a low driver threshold and a high opposing threshold at every stage give the fastest corner. Interchanging them gives the slowest. At 0.10 fF those same corners yield [39.650, 39.700] and [47.525, 47.575] ps. Two feasible points strictly beat both ends.

* All thresholds at 0.32 V give [39.54, 39.56] ps.
* All thresholds at 0.38 V give [47.71, 47.72] ps.

Subtracting 39.56 from 47.71 proves the 8.15 ps separation. At 0.18 fF the all-low and all-high delays lie in [42.92, 42.93] and [51.93, 51.95] ps. The same subtraction gives 51.93 − 42.93 = 9.00 ps. Both comparisons use the closest ends of the witness intervals.

## What is checked

The proof uses voltage bands together with bounds on adjacent voltage combinations chosen by eliminating downstream capacitances. The vector field must point strictly inward relative to each moving face. A chord error bound reduces this continuous test to two strict slope comparisons per face per time step. A strict prefix below threshold excludes any earlier touch, even if the output could later reverse.

* [The argument](paper.tex) derives the ODE, cancellation, face test, current extrema beyond the supply rails, interpolation error, continuation and first-passage result.
* [The checker](verify.py) uses rational matrix elimination, splits the gate range at each hinge outside the rails, rounds projections outwards and checks the inequalities with integers. It verifies the five-cell cover and the witness inequalities. It trusts the mathematical derivation and its implementation in Python.
* [The tests](tests.py) compare the current evaluator with an independent branch calculation, sample the chord bounds and try invalid certificates and incomplete covers. Run `python3 -B tests.py`.
* [The optional search](search.c) integrates physical charges by a third-order method. It tries random interior vectors, distinct corners and projected finite-difference gradient steps. The review observed no violation in 11,616 simulations. Sampling is a diagnostic only.

To run the optional search with a C99 compiler, use `cc -O2 -std=c99 search.c -lm -o search` followed by `./search`. Point numbers 0 through 3 are all-low, all-high, low-driver/high-opponent and high-driver/low-opponent. To typeset the paper with Latin Modern fonts, run `pdflatex -interaction=nonstopmode -no-shell-escape paper.tex` twice in a scratch directory containing the source.

## How to read the proof data

Each [XZ stream](data/) expands to ASCII. Its header gives coupling in percent, observation set (`V` for voltage, `P` for voltage and pairs), steps per ps and a parameter label. The checker specifies the intended cases independently. For a point the two symbols per stage give the signs of (0.35 − driver threshold) and (opposing threshold − 0.35). For split drivers `h` means [0.32, 0.35] and `l` means [0.35, 0.38]. An asterisk leaves a coordinate free and `box` leaves all free.

Each subsequent line is one time step in sequence. For compression, every column stores its fifth backward difference with zero prehistory. Five running sums restore the integers. The observations are eight progress voltages followed, for `P`, by the eight pair values. For each observation, four integers give the lower middle and end controls, then the upper middle and end controls, in units of 10⁻¹² V. Start controls are the previous end controls, initially zero.

The files are proposed bounds. The original proposal procedure initialized each curve flat at the previous endpoint. It repeatedly bounded the two endpoint slopes of all faces, moved each slope outward by 2 × 10⁻⁸ V/ps, and used these slopes divided by twice the step rate as successive control increments, rounding to the control grid. After eleven floating-point sweeps it saved the proposed curves. The independent verifier needs only the controls. Convergence and rounding of the proposal procedure play no role in acceptance.

## Limits

The intervals apply to the specified load, stimulus, initial state, rates and reverse-conducting level-1 law. There is no claim that a witness is optimal, that a crossing is unique or that commercial tools use this particular pair of corners. Bounding each term separately does not require offsets to change over time. The five-cell proof uses one cell for the whole run. These results say nothing about arbitrary parameter switching, process yield, longer paths or fabricated devices.

## Review and reuse

The proofs, programs and text were produced with heavy use of AI systems. Two independent AI reviews re-derived the main proof steps. The first also wrote a separate exact checker and simulator. No human expert or journal has reviewed this work.

By dIHlHIb. [MIT for code and certificate data, CC BY 4.0 for text](LICENSE). See [CITATION.cff](CITATION.cff).
