# Changes in version 1.6.0

Three preprints with editable sources and finite checks. The catalogue now contains 57 distinct works.

- [Strict monotonicity of universal candidate-list constants for quantum state discrimination](../papers/candidate-list-discrimination/main.pdf). Lee and Lami asked whether universal pretty-good measurement constants decrease with longer lists. This paper gives a strict separation at every step. Exact interior values remain undetermined.
- [Finite enlargement of quantum extensions with overlapping marginal requests](../papers/finite-enlargement/main.pdf). Starting from one common smaller extension, how much error is needed to add sites? For dimension four, the worst gap from three to four sites is exactly 2/15.
- [Moment thresholds for quantum marginal compatibility with random labels](../papers/random-labels/main.pdf). With independent uniform labels that cannot be chosen, the first separating moment controls preparation counts at a fixed gap. This gives no general runtime guarantee.

## Reading the two extension papers

The [earlier one-sided result](../papers/one-sided-extensions/main.pdf) gives a distance to separable states. The [finite enlargement paper](../papers/finite-enlargement/main.pdf) instead changes the number of sites. In dimension four, the former value at three sites is 8/15 and the worst gap from three to four sites is 2/15. The [labelled testing paper](../papers/random-labels/main.pdf) counts preparations under a different observation model. All earlier editions remain intact.

The release also updates the catalogue, paper index, research overview, evidence guide, citation record, build date selection, contribution statement and manifest. The website update adds three paper records, maintains original dates and links the affected editions.

# Changes in version 1.5.0

Three preprints with editable sources and finite checks. The catalogue now contains 54 distinct works.

- [A compact analytic family of flat spacetimes with no common finite identifying order](../papers/flat-vacuum/main.pdf). Two nonisometric flat spacetimes agree on random causal orders through 385,904 events. Each pair eventually separates, yet no sample size works uniformly for the family.
- [Moment degree and the cost of learning from repeated Bernoulli trials](../papers/bernoulli-budgets/main.pdf). To learn an arbitrary distribution of coin biases, varying the repeat counts gives a faster expected Wasserstein rate than the best common count.
- [Sharp one-sided quantum extension bounds with an unrestricted reference](../papers/one-sided-extensions/main.pdf). How close must an extendible state be to separable? With any finite reference and fixed leaf dimension d, the sharp leading coefficient in half trace distance is floor(d²/4).

## Dated reading notes · 21 December 2026

The [variance paper](../papers/quantum-recovery-variance/main.pdf) records an open finite binary multiplier question. In the same full-cube setting the [separating-questions theorem](../papers/separating-questions/main.pdf) gives the sharp multiplier on mean separately optimized bit error, Cₙ = n + √(n(n−1)). The [earlier five-bit upper bound](../papers/quantum-word-recovery/main.pdf) of 9.7 remains valid. The exact multiplier is 5 + √20, about 9.47214. This does not settle arbitrary nonbinary alphabets.

For unrestricted binary three-flats the [parity restriction paper](../papers/parity-punctured-flats/main.pdf) gives 5/13 ≤ κ₃ < 0.42729736. The [earlier bound](../papers/punctured-binary-flats/main.pdf) and [entropy formula and intermediate bound](../papers/flat-covering/main.pdf) remain part of the record. The strict upper endpoint is an asymptotic bound. The numerical exponent is still unknown.

These are cross-references. No previous manuscript has been replaced. The earlier four-bit, positive-density and Boolean recovery notices remain in the history.

The release also updates the catalogue, paper index, research overview, evidence guide, citation record, build date selection, contribution statement and manifest. The website update adds three paper records, maintains original dates and links the affected editions.

# Changes in version 1.4.0

Three additional papers and one [correction](../papers/boolean-recovery/CORRECTION.md) follow. The fourth entry revises the same work. Earlier notes below reflect their respective versions with the corrected qualification.

- [A counterexample to the pointwise decoding conjecture for quantum random access codes](../papers/pointwise-qrac/main.pdf). A five-bit, four-qubit code refutes the pointwise guarantee in Conjecture 1 of Lin and de Wolf (arXiv:2506.01903v1). Their averaged results are unaffected.
- [Quantum recovery from separating binary questions](../papers/separating-questions/main.pdf). Separating binary questions give a bound on identification error. The sharp multiplier on mean bit error on the full cube is n + √(n(n−1)).
- [Parity restrictions and the exponent of punctured binary flats](../papers/parity-punctured-flats/main.pdf). Parity restriction separates one-bit and unrestricted thresholds for d ≥ 3. For binary three-flats the unrestricted exponent lies in [5/13, 0.42729736).
- [Boolean recovery from separately optimized quantum bit tests](../papers/boolean-recovery/main.pdf). The inequality applies to k ≥ 1. The equality classification assumes k ≥ 2 and positive function error. The zero-trace case precedes normalization.

# Changes in version 1.3.0

Nine papers join the 39 unchanged manuscript folders in [version 1.2.0](https://github.com/FSD-roedgaard/fsd-research/releases/tag/v1.2.0). The new flat construction improves the unrestricted upper bound. The split-validation restriction in the earlier paper remains relevant. The Boolean decision theorem concerns one function and left general word recovery open in that version. The two growth papers compare fixed-size samples with complete growing prefixes. The [evidence index](../reproduction/index.md) distinguishes formal components, computational evidence and written arguments. Priority and independent validation are open.

- [Smaller sets for punctured binary flats via common linear checks](../papers/flat-covering/main.pdf). The unrestricted binary three-flat exponent is below 0.42729823688903. An entropy infimum over all block lengths characterizes the exponent. The exact numerical value stays open.
- [Robust self-testing and optimal moments for two-row magic rectangles](../papers/magic-rectangles/main.pdf). The proposed error bound for the two-row game is of order n^(9/2) times the square root of the score deficit. Optimal first-level moments with cross terms are unique only for two or three columns.
- [The exact cost of applying a preprocessed matrix to a new vector](../papers/preprocessed-matrix/main.pdf). With a fixed online program and free matrix-only preprocessing, the exact multiplication cost is max(m, ceil(n(m+1)/2)). The historical comparison with Winograd remains incomplete.
- [Exact multiplicative complexity of explicit cubic bent functions](../papers/graph-bent/main.pdf). A graph with q vertices and s edges gives a bent function on 2(q+s) inputs with exact cost q+2s binary AND gates.
- [The multiplicative complexity of symmetric quartic Boolean functions and truncated Hamming weight](../papers/symmetric-quartics/main.pdf). The exact AND count for a symmetric quartic differs from the usual two carry levels by at most one. The lowest bits of Hamming weight attain the column-compression bound.
- [Nine AND gates are necessary and sufficient for unrestricted Boolean multiplication in the field of order sixteen](../papers/field-sixteen/main.pdf). All four product bits together need nine binary ANDs with free affine operations and unrestricted reuse. Every affine hyperplane restriction needs eight.
- [Boolean recovery from separately optimized quantum bit tests](../papers/boolean-recovery/main.pdf). A sharp coefficient of 1 + sqrt(1 - 1/k) controls any Boolean decision on k bits. For k ≥ 2 and positive function error, equality forces parity or its complement and the signed cube structure.
- [Order-invariant growth with prescribed macroscopic cones](../papers/order-growth/main.pdf). A fixed past-finite order can reproduce all fixed-size statistics of a supplied cone while height and width exponents vary. The construction takes the cone as an input.
- [The entropy cost of interval-shaped pasts in random causal orders](../papers/history-test/main.pdf). Uniform birth lists have a sharp conditional cost for frequent near-full pasts. Under order-invariant growth, mean total variation distance from fresh interval samples tends to one.

## Previous additions

### Version 1.2.0

The earlier twenty-eight manuscript directories are unchanged. The catalogue at that version contains 25 research papers, 12 mathematical notes and two technical reports. These are author preprints. Review of proofs, bibliographic priority and independent reproduction is welcome.

The [storage rate paper](../papers/storage-capacity/main.pdf) answers the fixed-density question in [the earlier treatment](../papers/storage-computation-capacity/main.pdf) for the same fixed-program, common-encoder model. The finite integer optimum in general does not follow. The [sharp four-bit result](../papers/quantum-word-recovery/main.pdf) replaces the earlier numerical gap in the binary four-bit case of [simultaneous decoding](../papers/approximate-joint-decoding/main.pdf). [The variance estimate](../papers/quantum-recovery-variance/main.pdf) concerns the large-length limit. Neither result settles all finite alphabets and lengths. These advances do not alter the original papers or their recorded evidence.

### Additions in 1.2.0

- [The storage rate for delayed parities of disjoint Boolean products](../papers/storage-capacity/main.pdf). A single arbitrary Boolean encoder and a fixed circuit for each mask give the exact limiting storage rate for delayed parities of disjoint products. The integer optimum at general finite length is open.
- [Entropy bounds for punctured binary flats](../papers/punctured-binary-flats/main.pdf). For binary three-flats the lower exponent increases from 3/8 to 5/13. The upper value 3/7 is exact with a separate sublinear split-validation communication bound. The unrestricted gap remains.
- [The first distinguishing causal order in a smooth family of spacetimes](../papers/causal-order-separation/main.pdf). No one fixed order size separates a compact smooth one-parameter family, even though the full sequence does. The parameter dependence is smooth and fails to be analytic at zero.
- [Sharp four-bit recovery and stability of extremal quantum records](../papers/quantum-word-recovery/main.pdf). With one finite-dimensional quantum record, the sharp four-bit word error multiplier on mean optimal bit error is 4 + 2√3. The paper also treats equality, stability and a five-bit upper bound.
- [Recovering a word from incompatible bit tests and a variance inequality on the cube](../papers/quantum-recovery-variance/main.pdf). The sharp multiplier of mean bit error is 2r − 1/2 + O(r^(-1/4)) at large word length r. The accompanying vector estimate survives mixing in a perfectly readable sector.
- [Intergate rank, Walsh norm, and multiplicative complexity](../papers/intergate-rank/main.pdf). A penalty depending on the rank of gate dependencies adds a degree term to the logarithmic Walsh lower bound. This improves separate elementary bounds for high-degree bent functions.
- [Sharp trace distance and Bures angle bounds for inconsistent quantum transcripts](../papers/quantum-transcript-rounding/main.pdf). Sharp repair laws for the last record distinguish compatible nested constraints from arbitrary channel transitions. The intermediate records may change.
- [Euclidean rigidity from reunion probabilities for symmetric Markov semigroups](../papers/reunion-rigidity/main.pdf). For homogeneous symmetric dynamics, a scale-wise agreement condition on reunion laws forces a time ratio of one half and a Euclidean limit under additional compactness and nontriviality conditions.
- [Local limits for random walks selected by agreement under conjugation](../papers/reference-agreement/main.pdf). Agreement under random changes of reference selects a subgroup generated by finite conjugacy classes. Four independent descriptions suffice under the stated laws. Examples with two or three can fail.
- [Absorption times and deadline probabilities on growing chains with rare collective shocks](../papers/collective-shocks/main.pdf). A uniform logarithmic error controls forest estimates of mean absorption times and failure probabilities by exponential deadlines for growing lines with exponentially rare jumps.
- [Recovering a word when individual tests know the true prefix](../papers/truthful-prefix/main.pdf). Giving true earlier bits to each separate decoder can raise the ratio of word error to summed conditional errors above 2.84674. The limiting construction uses noncommuting terminal matrices. Four is an upper bound.
