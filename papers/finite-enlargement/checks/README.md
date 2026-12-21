# Reproducing the finite checks

Integer certificates in two bases, 5,120 dimensions and a channel identity on matrix units. General sectors require the proof.

Use Python 3.12 or 3.13 with assertions enabled in this directory. See [recorded output](expected.txt). Use NumPy for species.py. The second implementation uses the standard library, forms different basis differences and normalizes Schur complements by common gcd. Both recover nullity twelve.

~~~sh
python3 -I -B orbits.py
python3 -I -B species.py
~~~

See the [full argument](../main.pdf). All calculations and proof checks are author-side, with substantial generative AI assistance. No third-party validation is claimed.
