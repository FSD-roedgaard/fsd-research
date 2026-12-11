"""Prepare a local pdfTeX resource cache and build a standalone BibTeX8 binary."""

import argparse
import hashlib
import json
from pathlib import Path
import shutil
import subprocess


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("texlive_js", type=Path, help="local checkout at the locked revision")
    parser.add_argument("texlive_source", type=Path, help="local checkout at the locked revision")
    parser.add_argument("cache", type=Path, help="new local cache directory")
    parser.add_argument("--cc", default="cc")
    args = parser.parse_args()
    lock = json.loads(Path(__file__).with_name("typesetting-lock.json").read_text())
    cache = args.cache.resolve()
    if cache.exists() and any(cache.iterdir()):
        parser.error("Use an empty or new cache directory.")
    for project, checkout in (("pdftex", args.texlive_js), ("bibtex8", args.texlive_source)):
        for row in lock[project]["files"]:
            path = Path(row["path"])
            data = (checkout / path).read_bytes()
            if hashlib.sha256(data).hexdigest() != row["sha256"]:
                raise SystemExit(f"Source hash differs from the lock: {path}")
            dest = cache / path if project == "pdftex" else cache / "bibtex8" / path.name
            dest.parent.mkdir(parents=True, exist_ok=True)
            dest.write_bytes(data)
    subprocess.run([args.cc, *lock["bibtex8"]["compile_arguments"]],
                   cwd=cache / "bibtex8", check=True)
    print("Prepared", cache)


if __name__ == "__main__":
    main()
