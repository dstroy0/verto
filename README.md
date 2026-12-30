# Verto

[![build](https://github.com/dstroy0/verto/actions/workflows/build.yml/badge.svg?branch=main)](https://github.com/dstroy0/verto/actions/workflows/build.yml)
[![proofs](https://github.com/dstroy0/verto/actions/workflows/proofs.yml/badge.svg?branch=main)](https://github.com/dstroy0/verto/actions/workflows/proofs.yml)
[![bounds](https://github.com/dstroy0/verto/actions/workflows/bounds.yml/badge.svg?branch=main)](https://github.com/dstroy0/verto/actions/workflows/bounds.yml)
[![codeql](https://github.com/dstroy0/verto/actions/workflows/codeql.yml/badge.svg?branch=main)](https://github.com/dstroy0/verto/actions/workflows/codeql.yml)
[![sonarcloud](https://github.com/dstroy0/verto/actions/workflows/sonarcloud.yml/badge.svg?branch=main)](https://github.com/dstroy0/verto/actions/workflows/sonarcloud.yml)
[![quality gate](https://sonarcloud.io/api/project_badges/measure?project=dstroy0_verto&metric=alert_status)](https://sonarcloud.io/project/overview?id=dstroy0_verto)
[![docs](https://github.com/dstroy0/verto/actions/workflows/docs.yml/badge.svg?branch=main)](https://github.com/dstroy0/verto/actions/workflows/docs.yml)

The transpiler translates source code from one language to another.

- **Languages as tables.** A grammar table in [`src/lng/`](src/lng) defines each language, as a TSV
  file. The Lean 4 files in [`theory/lng/`](theory/lng) check the tables and the translation, and
  [Atlas](theory/theory/atlas) explains the method.
- **Two tables for a language.** The canonical table holds the proved symbols. The dirty table holds the known
  defects, each with its canonical symbol. A program in [examples/](examples) goes from C to Python and back to C
  through them. Lean proves that each such program moves 1:1.
- **g and gsm.** These are the two languages of the project: g, a high-level language, and gsm, an
  assembly language. Their tables are [`src/lng/gnascor_hol_lng.tsv`](src/lng/gnascor_hol_lng.tsv)
  and [`src/lng/gnascor_asm_lng.tsv`](src/lng/gnascor_asm_lng.tsv).
- **Code signatures.** A BLAKE3 hash of each line of code goes into a Merkle DAG. A seal can tie the
  vendor container to the code under the DAG's root, as measured boot does. Any tool that reads a
  TSV of BLAKE3 hashes can check the signature file.

[gnascor](docs/gnascor.md) describes g and gsm.

## Build

The sources compile with Clang.

```sh
git clone --recurse-submodules https://github.com/dstroy0/verto.git && cd verto
utils/test/compile_alone.sh         # each C source, with its submodules alone
```

The submodules are MMgr, embedded_types, export, base and tessera.

## Licensing

Verto is free to use under the AGPL, always. The commercial contract and the educator's license each bind the signer to each condition of use. [Licensing](docs/licensing.md) says which one governs a use.

**Author:** dstroy0 (Douglas Quigg) <dquigg123@gmail.com>
