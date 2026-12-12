# Sharp four-bit recovery and stability of extremal quantum records

R. B. Rødgaard, Foundational Scientific Discovery, Nuuk, Greenland

Read [the paper](main.pdf) or build [its source](main.tex) with pdfLaTeX at least twice, using the AMS classes. The first theorem concerns a known ensemble, arbitrary prior and one copy of any finite-dimensional quantum record. Its converse holds in every such dimension. The half-success strategy is established in the literature. The paper separates the universal linear bound and its equality segment from earlier endpoint results.

## Run the computations

Check the repository's SHA-256 manifest before running the code. From this paper directory, use an environment with Python 3.13.12 and NumPy 2.2.6. The complete replay also needs a C++17 compiler supporting signed 128-bit integers, such as Apple Clang 21. Set CXX to a compiler executable if the default c++ is unsuitable. Dependencies are external and are not included. The command to install NumPy is optional if already present.

```sh
python3 -m pip install -r requirements.txt
python3 -B replay.py
```

For only the central converse and one mutation control run `python3 -B replay.py --core-only`. Keep Python assertions enabled. No optimization solver or online service is needed for the checks once the dependencies are available. The C++ programs are built in temporary directories.

Compare with [the internal run](replay.txt). The checks cover the following parts of the argument.

- The two positive Gram matrices have orders 1,386 and 1,448. Cholesky factors proposed in floating point must satisfy exact integer inequalities. Slightly different factors are harmless when those inequalities pass.
- The difference identity survives 22,451 orbit checks and the normalization survives 2,159 even-parity orbit checks. Changing the first Gram integer by one must trigger an identity failure. A second algorithm preserves orientations and checks 44,294 and 4,163 orbits respectively.
- The alternate positivity and face checks, the rank calculations at primes 1,009 and 1,033, and the evaluation ranks for three and four bits support the weight and stability arguments. The local weight result gives no explicit radius. See [the three-bit paper](../three-bit-recovery/main.pdf) for the earlier unequal-weight theorem.
- Both five-bit implementations give the same rational bound below 1.94 on the sum of errors, hence at most 9.7 on their mean. Sharpness for five bits remains open.

The certificate archives contain integer data. The optional numerical search used to discover them is unnecessary for checking the conclusions. The physical interpretation, inequalities, perturbation and isometry arguments remain written proofs. The checks share AI-assisted provenance with the paper.

## Optional scalar checks in Lean

For an already configured Lean and Mathlib 4.19.0 environment, run the following command from this paper directory with the compiled imports available on LEAN_PATH.

```sh
lean -DwarningAsError=true formal/Four.lean
```

Alternatively, the following commands specify the intended clean Lake setup. They require access to external dependencies and their caches. The recorded internal run used compiled dependencies directly. The network installation path has not been tested here.

```sh
cd formal
lake update
lake exe cache get
lake env lean -DwarningAsError=true Four.lean
```

The statement of `support` assumes mass normalization, score and contrast formulas and pointwise affine domination. `contact` checks the value at one error and `least` assumes that score is attainable. `price` is an ancillary scalar quadratic bound. These are the four [axiom reports](formal/axioms.txt) expected. No Lean claim covers the certificate reader, operator argument, attainment by physical states or stability proof.
