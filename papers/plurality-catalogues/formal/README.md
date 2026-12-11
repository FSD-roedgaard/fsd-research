# Lean supplement

Lean 4.19.0 and Mathlib v4.19.0 revision `c44e0c8ee63ca166450922a373c7409c5d26b00b` are specified beside this document. With elan and access to these public dependencies, run `lake update`, `lake exe cache get`, and `sh replay.sh` in this directory. Upstream packages retain their own licenses. The replay compiles project modules into a new temporary directory in dependency order and prints axiom queries.

The recorded internal run started with empty project outputs. It reused available dependency objects. The available upstream build included a replacement proof of one Mathlib natural-number digits lemma with its original statement. An entirely fresh build from unchanged upstream sources is unconfirmed. Every supplied project source compiled. Fresh logs include benign tactic-linter warnings. The tail enumerations reported zero axioms; for logical and real-number declarations the exact subsets of `propext`, `Classical.choice` and `Quot.sound` are printed individually. There is no axiom-based substitute for a missing project proof in these checks.

## Statement scope

| Source and declaration | Hypotheses and conclusion |
|---|---|
| SharpCoefficient.lean, Verification.record_sharp_coefficient | With finite types and nonnegative coefficient C and query weights w, it equates the subset-cost inequalities for every finset and choice of representatives to a Bayes-risk inequality for every finite record type and every nonnegative mass array (normalization is unnecessary by homogeneity). The query weights are fixed independently of the record array. |
| ExactRecognition.lean, BinaryRecognition.exact_bayes_recognition | A finite identity-label domain with its cardinality fixed to at least five, binary questions with real nonnegative weights of total one, and the specified even population size and scale. It equates Bayes optimality at that coefficient with the local tests. |
| GlobalOptimum.lean, BinaryRecognition.binary_minimax | With finite nonempty label type L of cardinality at least three and finite query index type I, constructs a probability-weighted binary catalogue satisfying the risk bound and proves that any nonnegative coefficient valid on every nonnegative label mass array for any normalized catalogue is at least closedOptimum(|L|). |
| DuplicatedPair.lean, Plurality.DuplicatedPair.allSizes | Integer q at least two, concrete score on subsets of Fin(q+1), local pass through q and explicit full-set failure. |
| TernaryTail.lean and FourTail.lean, allProfiles | Closed decidable statements asserting the explicit integer inequalities for the finite enumeration ranges. Separate conditional real inequalities transfer those certificates to a score. |
| TernaryRobustWitness.lean | Closed checks of the numerator inequalities for the three-colour marked witness. |
| SwitchingReduction.lean, SignSwitching.normalizedSwitchingThreshold | Exact algebraic equivalence for the stated switching construction and normalized threshold; the complexity-class conclusion also uses an external known NP-complete problem. |

Each source carries the literal theorem declaration and its quantified assumptions. The full marked-profile reduction, powers-of-two argument, general computations of the least cutoffs, and computer-assisted mathematical assembly have written proofs. The log lists all declarations queried, including supporting lemmas.

## Negative control

Make a temporary copy of FourTail.lean, replace `1118+(if k==40 then 25 else 0)` by `4118+(if k==40 then 25 else 0)`, and run it through the same Lean environment. The file mutation.expected.txt gives the failed kernel decision obtained for the changed predicate. Lean prints its error-recovery placeholder axiom after the error; the mutated process returned exit 1. No accepted declaration or fresh-success log uses that placeholder.
