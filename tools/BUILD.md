# Typesetting the manuscripts

Each paper has an editable `main.tex` in the AMS article class. The PDF build uses Computer Modern text and mathematics. Papers with a separate BibTeX database include the generated `main.bbl` or use `references.tex` as the typeset bibliography. The scientific verification programs are described separately in each paper directory.

## Standard TeX Live

With Python 3, pdfLaTeX, the AMS packages and BibTeX installed, run this command from the repository root. It compiles every paper locally and places the PDF alongside its sources. Set the log directory to a writable location.

```sh
python3 tools/build.py --logs /tmp/paper-logs
```

To compile just one paper, append the path to its directory. Alternatively, run pdfLaTeX in that directory, run `bibtex main` if the document calls `\bibliography`, then run pdfLaTeX twice more. Modern TeX Live releases can yield different pagination.

## Replaying the pinned typesetter

The checked build used pdfTeX 3.1415926-1.40.11 (TeX Live 2010 engine), a LaTeX2e 2015/10/01 patch-level 1 format, AMS article v2.20.2, Node.js 24.21.0, and the standalone Extended BibTeX 4.03 for papers using BibTeX. Git revision and SHA-256 file locks are in `typesetting-lock.json`. The two public software repositories can be acquired independently of any manuscript. Obtain the exact revisions shown here and make both checkouts available locally.

| Upstream source | Revision |
| --- | --- |
| [manuels/texlive.js](https://github.com/manuels/texlive.js) | `8bc93d95d38f74763611eb58db31b909a1ab24d8` |
| [TeX-Live/texlive-source](https://github.com/TeX-Live/texlive-source) | `fb659d93dd30264e55d83987922ccee962f33248` |

With Node.js, Python 3, a Unix C compiler and the two checkouts available, run:

```sh
python3 tools/prepare-typesetter.py /path/to/texlive.js /path/to/texlive-source /tmp/paper-tex-cache
python3 tools/build.py --logs /tmp/paper-logs \
  --pdftex-js /tmp/paper-tex-cache --bibtex8 /tmp/paper-tex-cache/bibtex8/bibtex8
```

The tested host used macOS on ARM64. The recorded build used these locked software files on disk. These scripts read local files. The compiler's virtual filesystem contains the pinned resources, the source files for the current paper, and temporary cross-reference data. The fixed UTC build time stabilizes the legacy engine's PDF metadata and file identifier. After each build the script checks the final log for unresolved references, unavailable fonts and missing characters. A rendered PDF and a resolved bibliography are typesetting checks. Mathematical reproduction requires performing the checks described with the paper.

The JavaScript translation of pdfTeX, TeX files, fonts and BibTeX sources remain governed by their respective upstream terms. The repository provides preparation scripts and hashes and obtains those resources from local upstream checkouts. Retain the upstream notices and review the applicable licenses if bundling the tools or font programs for redistribution.

The pinned JavaScript engine retains a fixed metadata date of 10 December 2026 for the first 28 papers. It uses 12 December 2026 (UTC minus two hours in the PDF metadata) for the twenty additions from versions 1.2.0 and 1.3.0, except the revised Boolean article. The three additions and one revision in 1.4.0 use 15 December 2026 at UTC minus two hours. Use the distributed directory names. These deterministic metadata dates do not record publication priority.

For the three papers added in 1.5.0 the pinned build uses 21 December 2026, UTC minus two hours. Earlier date settings are retained.

For the three papers added in 1.6.0 the pinned build uses 21 December 2026, UTC minus two hours. Earlier date settings are retained.
