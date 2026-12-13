# Foundational Scientific Discovery

Foundational Scientific Discovery is an independent research programme in Nuuk, Greenland. Version 1.3.0 adds [nine mathematical preprints](docs/changes.md) to the [39 manuscripts in version 1.2.0](https://github.com/FSD-roedgaard/fsd-research/releases/tag/v1.2.0). All 48 manuscripts are available below. The [v1.1.0 release](https://github.com/FSD-roedgaard/fsd-research/releases/tag/v1.1.0) preserves the earlier collection of 28. The [v1.0.0 release](https://github.com/FSD-roedgaard/fsd-research/releases/tag/v1.0.0) archives the first three preprints. Each paper is accompanied by the methods and evidence available for reproduction.

- [Publication catalogue](docs/catalogue.md)
- [Portfolio overview](docs/overview.md)
- [Paper index with local PDF and LaTeX links](docs/index.html)
- [Verification and dependencies](reproduction/README.md)
- [Version and rights information](RIGHTS.md)
- [AI assistance and verification scope](AI-ASSISTANCE.md)
- [Corrections and reproducibility](CORRECTIONS.md)

Each folder in `papers/` contains the editable manuscript, its bibliography, the typeset PDF and any paper-specific evidence. Read the model and limitations before comparing results across papers. The programme used extensive AI assistance for exploration, proof development, computation, verification, literature analysis and writing. The evidence supplied here records internal checks. The programme contact is [R. B. Rødgaard](https://orcid.org/0009-0007-6509-2208).

## Verify the files

From the repository root, verify the release manifest before running a paper's code. On macOS use `shasum -a 256 -c SHA256SUMS.txt`; on systems with GNU coreutils use `sha256sum -c SHA256SUMS.txt`. A hash confirms file identity. The proof scope and validation status are recorded with the individual manuscript.
