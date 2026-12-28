# Verto

The transpiler translates source code from one language to another.

- **Languages as tables.** A grammar table in [`src/lng/`](src/lng) defines each language, as a TSV
  file. The Lean 4 files in [`theory/lng/`](theory/lng) check the tables and the translation, and
  [Atlas](theory/theory/atlas) explains the method.
- **g and gsm.** These are the two languages of the project: g, a high-level language, and gsm, an
  assembly language. Their tables are [`src/lng/gnascor_hol_lng.tsv`](src/lng/gnascor_hol_lng.tsv)
  and [`src/lng/gnascor_asm_lng.tsv`](src/lng/gnascor_asm_lng.tsv).
- **Targets.** The transpiler writes SASS, the machine code of NVIDIA GPUs, for each architecture.
  It also writes VHDL, which Yosys and GHDL check.
- **Unknown targets.** An implementation of Angluin's L\* algorithm learns how a target
  behaves when it has no documentation.
- **A container for vendor code** ([`src/cu/transpiler/vendor_bin_layouts/`](src/cu/transpiler/vendor_bin_layouts)).
  It holds machine code at run time.
- **Code signatures.** A BLAKE3 hash of each line of code goes into a Merkle DAG. A seal can tie the
  vendor container to the code under the DAG's root, as measured boot does. Any tool that reads a
  TSV of BLAKE3 hashes can check the signature file.

[gnascor](docs/gnascor.md) describes g and gsm.

## Build

The sources compile with Clang, and the CUDA sources with nvcc.

```sh
git clone --recurse-submodules https://github.com/dstroy0/verto.git && cd verto
utils/test/compile_alone.sh         # each C source, with its submodules alone
utils/test/compile_cu_alone.sh      # each CUDA source, with its submodules alone
```

The submodules are MMgr, embedded_types, export, base, tessera and orior.

## Licensing

Verto is free to use under the AGPL, always. The commercial contract and the educator's license each bind the signer to each condition of use. [Licensing](docs/licensing.md) says which one governs a use.

**Author:** dstroy0 (Douglas Quigg) <dquigg123@gmail.com>
