# Reproducing this collection

See the [paper-by-paper evidence index](index.md) for the relevant entry point and its proof scope. Use separate working directories for each project. Some papers cite results and dependencies in the other folders. Start with its manuscript and the evidence scope in that paper or its accompanying README. A text proof, a numerical test at selected dimensions, a finite exact certificate and a Lean theorem with named assumptions answer different questions. The internal checks were performed on the same host. Independent replay and specialist assessment remain open.

## Typesetting

The main source in each paper directory is `main.tex`. The [verified build instructions](../tools/BUILD.md) describe the version-locked offline route and the conventional pdfLaTeX route. The internal PDFs were produced by pdfTeX with the AMS article class, using BibTeX where a bibliography database is present. Different compiler releases, fonts and timestamps can change PDF bytes.

## Mathematical checks

Use the supplied per-paper script and environment instructions. Exact counts, sign checks and negative controls are described alongside the papers. Numerical tolerances and formal proof coverage are specific to each result. A theorem declaration is evidence for the definitions it uses, and the manuscript may need a separate written argument identifying those definitions with the statistical or physical model.

For the common Lean environment see [the Lean dependency notes](lean/README.md). Empty output or a cached object alone does not establish a fresh proof check. The portable commands call external software under its own licence. The large noncommutative certificate modules can be resource-intensive.
