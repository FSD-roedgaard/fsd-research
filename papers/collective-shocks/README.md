# Absorption times and deadline probabilities on growing chains with rare collective shocks

R. B. Rødgaard · Foundational Scientific Discovery, Nuuk, Greenland

A probability note on continuous-time birth–death chains. Each additional jump has total rate at most $e^{-cn}$ per ordered pair. Ordinary rates have a linear budget on the sum of their absolute logarithms. Under these conditions Theorem 2.1 approximates the logarithms of mean absorption times and probabilities of absorption by time $e^{nh}$ to within $O(\log n)$ for $h$ bounded above and away from zero. The deterministic deadline estimate does not assume an exponential lifetime law.

Pitman and Tang give the established finite-chain forest formulas. The question here is the error when using extreme forest weights as the state space grows. Section 4 shows why an extension to general graphs needs additional hypotheses and sums over ordinary completions. The note makes no priority claim. The author contribution and extensive AI assistance are described on pages 8–9.

## Reproduction

From this directory use pdfLaTeX with AMS classes and fonts. The references are included directly.

```sh
pdflatex -halt-on-error main.tex
pdflatex -halt-on-error main.tex
pdflatex -halt-on-error main.tex
```

The finite checks use the Python standard library. Use CPython 3.9 or newer with assertions enabled. The checks were run with 3.9.6 and 3.13.12.

```sh
python3 evidence/check.py
python3 evidence/negative.py
```

The first command produces [expected.txt](evidence/expected.txt). The second checks the normal output, replaces cumulative cut crossings by jumps landing exactly at the cut in memory, and confirms rejection by the diagonal test. Its success message reads `PASS. Normal output matched and the altered cut recurrence failed.`

| Computation | Boundary of evidence |
|---|---|
| 40 rational comparisons against finite linear systems | Mean and independent exponential-clock probabilities for 2–6 transient states |
| 770 rational diagonal comparisons | Lemma 3.1 on generated one-sided jump chains with 2–12 transient states |
| Enumeration for 2, 3 and 4 levels | Sums and individual maxima for the two-state-per-level example |

The checks test finite identities. The uniform estimates, asymptotic example, and passage from a random clock to a deterministic deadline rely on the mathematical proofs. This is internal computational evidence. No proof assistant or independent human review is claimed.
