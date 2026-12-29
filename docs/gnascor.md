# The language: gnascor

The goal is to compile a program written in gnascor into any language, even one that nobody saw before. The goal is also a proof that it is the same program everywhere. When the target language is unknown, the engine works it out with questions to it.

- [gnascor.md](https://github.com/dstroy0/verto/blob/main/theory/workbooks/transpiler/gnascor.md) describes the language part by part.
- [The plan of the protocol](https://github.com/dstroy0/LStar/blob/main/theory/workbooks/Lstar_protocol/protocol_plan.md) lists the work still open.

There are two pieces:

- **gnascor** is the internal language. `.g` is the high order language and `.gsm` is its assembly. gnascor is a design, and not a discovery, and you write programs in it. Its vocabulary does not change.
- **`L*`** maps gnascor onto each target's own definitions. This is the part the engine works out.

**The language rests on one idea: information is coherence.** A description at its Kolmogorov complexity has no repetition in it. Every bit counts, and no part of it predicts another. A system at full coherence has the same property, seen from the other side. Its parts agree, and the friction between them is as low as it can go. The idea is that compression and coherence are the same measurement from two directions.

This is the start point of the design. It is not a result, and each part built on it has a test of its own.

Before you meet any system, what you know is relations. `1,1 -> 2` is a relation, not an addition, because addition is a definition. Every system that computes agrees on the relation, and each one defines it in its own way.

## The branch pair

Two branches combine into a pair, and each pair has a four-character name:

| left branch | right branch | pair state | mnemonic | meaning                                                     |
| ----------- | ------------ | ---------- | -------- | ----------------------------------------------------------- |
| lead (1,0)  | void (0,0)   | [lead, void] | core   | The primary intent persists; the secondary path dissolved.  |
| rite (0,1)  | lead (1,0)   | [rite, lead] | shift  | Focus has migrated from the left domain to the right.       |
| dual (1,1)  | void (0,0)   | [dual, void] | echo   | An amplified state is sustained without new external input. |
| dual (1,1)  | dual (1,1)   | [dual, dual] | nexus  | Max systemic coherence; both major systems are aligned.     |

Each branch is a state, and every state is its two bits. A pair `[ ]` holds two branches at once, and a sequence `< >` holds one state over two cycles.

## The transpiler

The transpiler translates source code from one language to another.

| directory | what it holds |
| --- | --- |
| [`src/lng/`](https://github.com/dstroy0/verto/tree/main/src/lng) | a grammar table for each language, as a TSV file |
| [`theory/lng/`](https://github.com/dstroy0/verto/tree/main/theory/lng) | the Lean 4 files that check the tables and the translation |
| [`theory/theory/atlas/`](https://github.com/dstroy0/verto/tree/main/theory/theory/atlas) | the paper that explains the method |

The query protocol, which asks an unknown target, is in [LStar](https://github.com/dstroy0/LStar).

**Author:** dstroy0 (Douglas Quigg) <dquigg123@gmail.com>
