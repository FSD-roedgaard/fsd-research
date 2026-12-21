# Reproduction

Use Python 3.10 or later, standard library only, with assertions enabled. From this folder run

    python3 -B certificates.py
    python3 -B partitions.py
    python3 -B tensor.py

Compare with expected.txt. These finite checks supplement the proofs. The rational simplex checks primal and dual witnesses. The tensor calculation constructs small Choi operators without calling the simplex. For other levels import partitions and sector from partitions.py and maximize sector(v)[0] over v in partitions(k,d). Cost increases with both parameters.

Original programs under the MIT license in the repository. No input data or network access required.
