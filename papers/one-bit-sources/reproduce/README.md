# Exact finite checks

Run `python3 -B replay.py` from this directory with assertions enabled. Tested with CPython 3.9.6, standard library only. Each named script can also be run directly. The replay compares its output byte-for-byte with the supplied expected output and runs a temporary deliberately incorrect variant. The expected final line is `PASS deliberately altered assertion rejected`.

Every input sign string at dimensions 6, 10, 14 and 18 is counted under both priors and both tie rules. The output reports two aggregate accuracies, their conditional differences and the tie probability as exact fractions. The mutation doubles the claimed separation between the tie rules. There is no external simulation, fitted rate, or kernel proof of the asymptotic sample bounds.
