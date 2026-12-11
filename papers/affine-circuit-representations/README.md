# Reproduction

Compile with `pdflatex main.tex` twice. The typeset bibliography is in references.tex and the editable bibliographic entries are in references.bib.

Run `python3 -B checks/check.py` from this directory. The program uses only the Python standard library. Expected output is in checks/expected.txt. Locally exercised with Python 3.9.6. A new machine may use this exact version to match the execution environment.

Formal sources, versions, scope, and replay instructions are in formal/README.md.
