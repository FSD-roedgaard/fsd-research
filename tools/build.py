"""Build one or more AMS papers locally. Run with --help for options."""

import argparse
import concurrent.futures
import hashlib
import json
import os
from pathlib import Path
import re
import shutil
import subprocess
import tempfile


ADDITIONS = {
    "flat-covering",
    "magic-rectangles",
    "preprocessed-matrix",
    "graph-bent",
    "symmetric-quartics",
    "field-sixteen",
    "boolean-recovery",
    "order-growth",
    "history-test",

    "storage-capacity",
    "punctured-binary-flats",
    "causal-order-separation",
    "quantum-word-recovery",
    "quantum-recovery-variance",
    "intergate-rank",
    "quantum-transcript-rounding",
    "reunion-rigidity",
    "reference-agreement",
    "collective-shocks",
    "truthful-prefix",
}


def run(command, cwd, log, env=None):
    completed = subprocess.run(command, cwd=cwd, stdout=subprocess.PIPE,
                               stderr=subprocess.STDOUT, env=env)
    log.write_bytes(completed.stdout)
    if completed.returncode:
        raise RuntimeError(f"{cwd.name}: {log}\n" + completed.stdout.decode("utf-8", "replace")[-1600:])


def sha256(path):
    return hashlib.sha256(path.read_bytes()).hexdigest()


def build(source, options):
    root = source.parent
    out = options.logs / root.name
    out.mkdir(parents=True, exist_ok=True)
    with tempfile.TemporaryDirectory() as temp:
        working = Path(temp)
        for pattern in ("*.tex", "*.bib", "*.bbl", "*.sty", "*.cls", "*.bst"):
            for file in root.glob(pattern):
                shutil.copyfile(file, working / file.name)
        if options.pdftex_js:
            command = ["node", str(Path(__file__).with_name("pdftex-js.cjs").resolve()),
                       str(options.pdftex_js), str(working / "main.tex"), str(working)]
        else:
            command = ["pdflatex", "-no-shell-escape", "-halt-on-error",
                       "-interaction=nonstopmode", "main.tex"]
        environment = dict(os.environ, TZ="Etc/GMT+2" if root.name in ADDITIONS else "UTC", FSD_BUILD_DAY="12" if root.name in ADDITIONS else "10")
        if root.name in ('pointwise-qrac', 'separating-questions', 'parity-punctured-flats', 'boolean-recovery'):
            environment.update(TZ="Etc/GMT+2", FSD_BUILD_DAY="15")
        if root.name in ('flat-vacuum', 'bernoulli-budgets', 'one-sided-extensions'):
            environment.update(TZ="Etc/GMT+2", FSD_BUILD_DAY="21")
        if root.name in ('candidate-list-discrimination', 'finite-enlargement', 'random-labels'):
            environment.update(TZ="Etc/GMT+2", FSD_BUILD_DAY="21")
        run(command, working, out / "pass1.txt", environment)
        aux = (working / "main.aux").read_text(encoding="latin1")
        if r"\bibdata{" in aux:
            if options.bibtex8:
                shutil.copyfile(options.pdftex_js / "texlive/texmf-dist/bibtex/bst/amscls/amsplain.bst",
                                working / "amsplain.bst")
                command_bib = [str(options.bibtex8), "-8", "main"]
            else:
                command_bib = ["bibtex", "main"]
            run(command_bib, working, out / "bibliography.txt", environment)
            shutil.copyfile(working / "main.bbl", root / "main.bbl")
        run(command, working, out / "pass2.txt", environment)
        run(command, working, out / "pass3.txt", environment)
        final = (working / "main.log").read_text(encoding="latin1")
        if re.search(r"undefined references|undefined citations|multiply defined|Missing character:|Font .* not loadable|Label\(s\) may have changed", final, re.I):
            raise RuntimeError(f"{root.name} has an unresolved reference, font or glyph. See {out}.")
        shutil.copyfile(working / "main.log", out / "main.log")
        shutil.copyfile(working / "main.aux", out / "main.aux")
        hashes = {}
        for ext in ("*.tex", "*.bib", "*.bbl", "*.sty", "*.cls", "*.bst"):
            for original in sorted(root.glob(ext)):
                staged = working / original.name
                if not staged.exists() or sha256(original) != sha256(staged):
                    raise RuntimeError(f"The source changed during compilation: {original}")
                hashes[original.name] = sha256(staged)
        shutil.copyfile(working / "main.pdf", root / "main.pdf")
        receipt = {"paper": root.name, "inputs_sha256": hashes,
                   "pdf_sha256": sha256(working / "main.pdf"),
                   "final_log_sha256": sha256(working / "main.log")}
        (out / "receipt.json").write_text(json.dumps(receipt, indent=2) + "\n", encoding="utf-8")
        return root.name


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("papers", nargs="*", type=Path, help="paper directories; default is all")
    parser.add_argument("--logs", type=Path, required=True, help="directory for compilation logs")
    parser.add_argument("--pdftex-js", type=Path, help="optional pinned pdfTeX JavaScript cache")
    parser.add_argument("--bibtex8", type=Path, help="optional standalone BibTeX8 for the pinned cache")
    parser.add_argument("--jobs", type=int, default=1)
    options = parser.parse_args()
    options.logs = options.logs.resolve()
    if options.pdftex_js:
        options.pdftex_js = options.pdftex_js.resolve()
    if options.bibtex8:
        if not options.pdftex_js:
            parser.error("--bibtex8 also requires --pdftex-js")
        options.bibtex8 = options.bibtex8.resolve()
    dirs = options.papers or sorted(Path(__file__).resolve().parents[1].joinpath("papers").glob("*"))
    with concurrent.futures.ThreadPoolExecutor(max_workers=options.jobs) as pool:
        pending = {pool.submit(build, d.resolve() / "main.tex", options): d for d in dirs if (d / "main.tex").exists()}
        failures = []
        for task in concurrent.futures.as_completed(pending):
            try:
                print("Built", task.result(), flush=True)
            except Exception as exc:
                failures.append(str(exc))
                print(str(exc), flush=True)
        if failures:
            raise SystemExit(1)


if __name__ == "__main__":
    main()
