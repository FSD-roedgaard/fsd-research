# Research portfolio

Foundational Scientific Discovery is an independent research programme in Nuuk, Greenland. These papers study what a restricted observation, measurement, or computation can establish. Each paper contains its own model and proof; similarly named resources may have different meanings across papers.

The research received extensive AI assistance in exploration, mathematical derivation, formal proof work, computation, literature analysis, and manuscript preparation. The verification records describe internal checks.

## Version 1.6.0 additions

- [Strict monotonicity of universal candidate-list constants for quantum state discrimination](../papers/candidate-list-discrimination/main.pdf). Lee and Lami asked whether universal pretty-good measurement constants decrease with longer lists. This paper gives a strict separation at every step. Exact interior values remain undetermined.
- [Finite enlargement of quantum extensions with overlapping marginal requests](../papers/finite-enlargement/main.pdf). Starting from one common smaller extension, how much error is needed to add sites? For dimension four, the worst gap from three to four sites is exactly 2/15.
- [Moment thresholds for quantum marginal compatibility with random labels](../papers/random-labels/main.pdf). With independent uniform labels that cannot be chosen, the first separating moment controls preparation counts at a fixed gap. This gives no general runtime guarantee.

## Version 1.5.0 additions

- [A compact analytic family of flat spacetimes with no common finite identifying order](../papers/flat-vacuum/main.pdf). Two nonisometric flat spacetimes agree on random causal orders through 385,904 events. Each pair eventually separates, yet no sample size works uniformly for the family.
- [Moment degree and the cost of learning from repeated Bernoulli trials](../papers/bernoulli-budgets/main.pdf). To learn an arbitrary distribution of coin biases, varying the repeat counts gives a faster expected Wasserstein rate than the best common count.
- [Sharp one-sided quantum extension bounds with an unrestricted reference](../papers/one-sided-extensions/main.pdf). How close must an extendible state be to separable? With any finite reference and fixed leaf dimension d, the sharp leading coefficient in half trace distance is floor(d²/4).

## Version 1.4.0 additions and correction

- [A counterexample to the pointwise decoding conjecture for quantum random access codes](../papers/pointwise-qrac/main.pdf). A five-bit, four-qubit code refutes the pointwise guarantee in Conjecture 1 of Lin and de Wolf (arXiv:2506.01903v1). Their averaged results are unaffected.
- [Quantum recovery from separating binary questions](../papers/separating-questions/main.pdf). Separating binary questions give a bound on identification error. The sharp multiplier on mean bit error on the full cube is n + √(n(n−1)).
- [Parity restrictions and the exponent of punctured binary flats](../papers/parity-punctured-flats/main.pdf). Parity restriction separates one-bit and unrestricted thresholds for d ≥ 3. For binary three-flats the unrestricted exponent lies in [5/13, 0.42729736).
- [Boolean recovery from separately optimized quantum bit tests](../papers/boolean-recovery/main.pdf). The inequality applies to k ≥ 1. The equality classification assumes k ≥ 2 and positive function error. The zero-trace case precedes normalization.

## New in version 1.3.0

- [Smaller sets for punctured binary flats via common linear checks](../papers/flat-covering/main.pdf). The unrestricted binary three-flat exponent is below 0.42729823688903. An entropy infimum over all block lengths characterizes the exponent. The exact numerical value stays open.
- [Robust self-testing and optimal moments for two-row magic rectangles](../papers/magic-rectangles/main.pdf). The proposed error bound for the two-row game is of order n^(9/2) times the square root of the score deficit. Optimal first-level moments with cross terms are unique only for two or three columns.
- [The exact cost of applying a preprocessed matrix to a new vector](../papers/preprocessed-matrix/main.pdf). With a fixed online program and free matrix-only preprocessing, the exact multiplication cost is max(m, ceil(n(m+1)/2)). The historical comparison with Winograd remains incomplete.
- [Exact multiplicative complexity of explicit cubic bent functions](../papers/graph-bent/main.pdf). A graph with q vertices and s edges gives a bent function on 2(q+s) inputs with exact cost q+2s binary AND gates.
- [The multiplicative complexity of symmetric quartic Boolean functions and truncated Hamming weight](../papers/symmetric-quartics/main.pdf). The exact AND count for a symmetric quartic differs from the usual two carry levels by at most one. The lowest bits of Hamming weight attain the column-compression bound.
- [Nine AND gates are necessary and sufficient for unrestricted Boolean multiplication in the field of order sixteen](../papers/field-sixteen/main.pdf). All four product bits together need nine binary ANDs with free affine operations and unrestricted reuse. Every affine hyperplane restriction needs eight.
- [Boolean recovery from separately optimized quantum bit tests](../papers/boolean-recovery/main.pdf). A sharp coefficient of 1 + sqrt(1 - 1/k) controls any Boolean decision on k bits. For k ≥ 2 and positive function error, equality forces parity or its complement and the signed cube structure.
- [Order-invariant growth with prescribed macroscopic cones](../papers/order-growth/main.pdf). A fixed past-finite order can reproduce all fixed-size statistics of a supplied cone while height and width exponents vary. The construction takes the cone as an input.
- [The entropy cost of interval-shaped pasts in random causal orders](../papers/history-test/main.pdf). Uniform birth lists have a sharp conditional cost for frequent near-full pasts. Under order-invariant growth, mean total variation distance from fresh interval samples tends to one.

## Quantum information

- [Recovering a word when individual tests know the true prefix](../papers/truthful-prefix/main.pdf). Giving true earlier bits to each separate decoder can raise the ratio of word error to summed conditional errors above 2.84674. The limiting construction uses noncommuting terminal matrices. Four is an upper bound.
- [Sharp trace distance and Bures angle bounds for inconsistent quantum transcripts](../papers/quantum-transcript-rounding/main.pdf). Sharp repair laws for the last record distinguish compatible nested constraints from arbitrary channel transitions. The intermediate records may change.
- [Recovering a word from incompatible bit tests and a variance inequality on the cube](../papers/quantum-recovery-variance/main.pdf). The sharp multiplier of mean bit error is 2r − 1/2 + O(r^(-1/4)) at large word length r. The accompanying vector estimate survives mixing in a perfectly readable sector.
- [Sharp four-bit recovery and stability of extremal quantum records](../papers/quantum-word-recovery/main.pdf). With one finite-dimensional quantum record, the sharp four-bit word error multiplier on mean optimal bit error is 4 + 2√3. The paper also treats equality, stability and a five-bit upper bound.
- [A Haar quadratic form on maps from symmetric tensors](../papers/coherent-frame-identities/main.pdf). Haar integration gives spectral identities for symmetric-tensor maps and a localization estimate for rotations.
- [Coercivity of transition forms and recovery of a quantum channel](../papers/transition-forms/main.pdf). A quadratic form built from finitely many orthogonal pairs characterizes when near-perfect binary discrimination controls quantum channel recovery at fixed dimension.
- [Coordinate sections and boundary reduction for quantum guessing probabilities](../papers/guessing-caps/main.pdf). Bounds on optimal guessing probabilities describe sections of finite decision regions, with explicit hypotheses on the catalogue of allowed questions.
- [Discrimination with a late measurement direction and a flagged erasure](../papers/late-measurement-directions/main.pdf). When a measurement direction is revealed after possible loss of a quantum register, the optimal sign bias reduces to a maximization on a Euclidean ball.
- [Global and marginal cloning fidelities with a dimension-constrained output](../papers/limited-output-cloning/main.pdf). The joint cloning fidelity and the two marginal fidelities have distinct optima when one output passes through a dimension-limited register with classical assistance.
- [Optimal recovery and the loss retained by efficient environmental measurements](../papers/environmental-records/main.pdf). Recovery bounds quantify information left in environmental observations; finite examples distinguish commuting records from noncommuting ones.
- [Partition errors and asymmetric Bayes loss near orthogonal quantum records](../papers/near-orthogonal-decisions/main.pdf). Finite ensembles close to orthogonality admit bounds relating partition decisions and asymmetric Bayes losses.
- [Rank excess and stability of minimum-error quantum measurements](../papers/discrimination-rank/main.pdf). A spectral budget for minimum-error discrimination relates excess rank to the structure and stability of optimal measurements.
- [Sharp dimension-independent bounds for three-bit quantum recovery](../papers/three-bit-recovery/main.pdf). Optimal whole-word recovery and optimal coordinate guesses for a three-bit quantum record obey a sharp, dimension-independent polygonal bound. The attaining codes and parts of their rigidity already occur in the literature.
- [Simultaneous decoding bounds for finite-valued quantum readouts](../papers/approximate-joint-decoding/main.pdf). Explicit finite certificates give upper bounds for several decision catalogues beyond three bits. This earlier work left the sharp coefficient open. The four-bit question is resolved in the later paper on sharp four-bit recovery.
- [When does the square-root measurement preserve every quadratic Bayes decision?](../papers/quadratic-decisions/main.pdf). A fixed-prior classification asks when using the square-root measurement preserves every quadratic decision on a finite ensemble.

## Algorithms and computation

- [Intergate rank, Walsh norm, and multiplicative complexity](../papers/intergate-rank/main.pdf). A penalty depending on the rank of gate dependencies adds a degree term to the logarithmic Walsh lower bound. This improves separate elementary bounds for high-degree bent functions.
- [The storage rate for delayed parities of disjoint Boolean products](../papers/storage-capacity/main.pdf). A single arbitrary Boolean encoder and a fixed circuit for each mask give the exact limiting storage rate for delayed parities of disjoint products. The integer optimum at general finite length is open.
- [Advice and oracle queries for delayed parity recovery](../papers/parities-with-advice/main.pdf). How much advice is needed before a parity mask is known? Coherent and classical coordinate access give different exact limiting advice rates.
- [Canonical obstruction clutters for strong Horn-or-binary backdoors](../papers/clutters-of-strong-backdoors/main.pdf). Signed clause obstructions characterize a restricted SAT backdoor problem, with an explicit example showing sharp rank and limits of related extensions.
- [Coded storage for simultaneous and repeated product-parity queries](../papers/coded-batches/main.pdf). Simultaneous and repeated product-parity queries illustrate the difference between a reusable cache and gates shared within a single batch.
- [Covering bounds and one-gate frontiers for product parities](../papers/covering-and-batch-queries/main.pdf). Covering bounds and finite obstructions describe particular product-parity problems when the number and placement of fresh gates are prescribed.
- [Limits of affine representations for Boolean circuits](../papers/affine-circuit-representations/main.pdf). Affine representations of Boolean functions give finite counterexamples to proposed general simulation and additive accounting rules.
- [Rank distance and joint agreement in circuits for bilinear forms](../papers/bilinear-cache-and-shared-gates/main.pdf). Rank distance and simultaneous agreement constrain how stored functions and shared nonlinear operations can serve a bank of bilinear queries.
- [Storage and computation for product parities with arbitrary Boolean preprocessing](../papers/storage-computation-capacity/main.pdf). A fixed common bank of arbitrary Boolean functions serves all product-parity queries. The finite converse gives one exact interior rate, its slope, and a sparse law and threshold. The later paper on the storage rate extends the limiting result.

## Discrete mathematics

- [Entropy bounds for punctured binary flats](../papers/punctured-binary-flats/main.pdf). For binary three-flats the lower exponent increases from 3/8 to 5/13. The upper value 3/7 is exact with a separate sublinear split-validation communication bound. The unrestricted gap remains.
- [A four-domain obstruction to one-example compression on the pentagon](../papers/pentagon-compression-faces/main.pdf). A finite exhaustive search on the pentagon class tests a proposed inference from local compression witnesses to a shared compression rule.
- [Local recognition of extremal weighted plurality scores](../papers/plurality-catalogues/main.pdf). Weighted plurality after combining labels leads to local tests, equality and stability questions, and finite recognition thresholds.
- [One-bit recovery of a delayed coordinate under a dependent binary source](../papers/one-bit-sources/main.pdf). A dependent binary source changes the value of a single stored bit for a coordinate that will be specified later.
- [One-sided recognition of blocks in a Steiner triple system](../papers/membership-queries-on-triples/main.pdf). The optimal probability of recognizing a block in a Steiner triple system under a fixed query budget is determined by a counting argument and an attaining adaptive search.
- [Uniform stability under restriction for random monotone maps](../papers/restriction-of-random-monotone-maps/main.pdf). Random monotone maps on finite posets have a uniform stability problem under restriction, with extremal examples and explicit quantitative bounds.

## Probability and statistics

- [Absorption times and deadline probabilities on growing chains with rare collective shocks](../papers/collective-shocks/main.pdf). A uniform logarithmic error controls forest estimates of mean absorption times and failure probabilities by exponential deadlines for growing lines with exponentially rare jumps.
- [Local limits for random walks selected by agreement under conjugation](../papers/reference-agreement/main.pdf). Agreement under random changes of reference selects a subgroup generated by finite conjugacy classes. Four independent descriptions suffice under the stated laws. Examples with two or three can fail.
- [Euclidean rigidity from reunion probabilities for symmetric Markov semigroups](../papers/reunion-rigidity/main.pdf). For homogeneous symmetric dynamics, a scale-wise agreement condition on reunion laws forces a time ratio of one half and a Euclidean limit under additional compactness and nontriviality conditions.
- [Bayes error and divergence loss under coarsening of binary experiments](../papers/binary-coarsening-loss/main.pdf). Coarsening a binary statistical experiment changes both Bayes error and divergence. A posterior representation identifies how these losses differ.
- [Detecting a single Bernoulli change with passive bins and selectable groups](../papers/grouped-search/main.pdf). A single elevated Bernoulli cell can be observed through grouped labels. The sampling rules and information retained from failures determine the minimax number of observations.

## Foundational mathematics

- [The first distinguishing causal order in a smooth family of spacetimes](../papers/causal-order-separation/main.pdf). No one fixed order size separates a compact smooth one-parameter family, even though the full sequence does. The parameter dependence is smooth and fails to be analytic at zero.
- [Approximate stationarity from distributional and scalar observations](../papers/stationarity-and-observation/main.pdf). Distributional defects and scalar observations lead to distinct conclusions about approximate stationarity; finite examples identify the limits of inference.
- [Conditioning and observation costs for finite Sturmian window laws](../papers/sturmian-window-marginals/main.pdf). One-site marginals can determine the law of a finite Sturmian window under a fixed support assumption. Conditioning and observation costs are quantified.
- [Decision tables and the approximation of transposition for axial qubit experiments](../papers/transpose-of-qubit-experiments/main.pdf). Decision statistics and physical channel simulation are compared through an axial family of qubit experiments and a transposition obstruction.
