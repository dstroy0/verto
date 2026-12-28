# The monolith checked against our compiler

Written by `monolith_emit build/monolith/emit/monolith_tagged.listing all <this file>` and written again on every run. Each block of the monolith's tagged build is NVIDIA's writing of one precept. A row with an address is one of NVIDIA's instructions checked against our reader and our assembler; a row with a compiler column is our compiler's writing of the block's precept. Scheduler bits are 105 to 127, apart from the operation's. NVIDIA's text is written in ours: a memory operand whose descriptor the listing does not print is written term[UR4], the uniform register the kernel loads c[0x0][0x118] into. Operation bits apart only in a field the part does not read, every value of it answering as printed in `src/cu/transpiler/vendor_bin_layouts/nvidia/scaffolding/interface_sass_unprinted.md` or alike in `src/cu/transpiler/vendor_bin_layouts/nvidia/scaffolding/interface_sass_unprinted_forms.md`, are read as the same.

102 of NVIDIA's instructions read: 98 with no form in the machine file, 0 whose text a form matches and whose bits it does not, 4 whose text a form matches with an operand it places none of, 0 with operation bits apart, 0 apart only at bits the part does not read, 0 with scheduler bits apart.

| block | precept | address | NVIDIA | our reader | our assembler | scheduler | our compiler | difference |
|---|---|---|---|---|---|---|---|---|
| 1 | nop | 00040 | `IMAD.MOV.U32 R6, RZ, RZ, c[0x0][0x160]` | no form matches its text | refused | - |  | no form in the machine file |
| 1 | nop | 00050 | `IMAD.MOV.U32 R7, RZ, RZ, c[0x0][0x164]` | no form matches its text | refused | - |  | no form in the machine file |
| 1 | nop | 00060 | `LDG.E.STRONG.SYS R9, [R6.64]` | `LD.E R9, [R6.64], 0x0, R0` | refused | - |  | no form in the machine file |
| 1 | nop | 00070 | `IMAD.MOV.U32 R4, RZ, RZ, c[0x0][0x168]` | no form matches its text | refused | - |  | no form in the machine file |
| 1 | nop | 00080 | `IMAD.MOV.U32 R5, RZ, RZ, c[0x0][0x16c]` | no form matches its text | refused | - |  | no form in the machine file |
| 1 | nop | 00090 | `STG.E.STRONG.SYS [R4.64], R9` | no form matches its text | refused | - |  | no form in the machine file |
| 1 | nop |  |  |  |  |  | `the passage, no instruction` | none: NVIDIA's block is the passage |
| 2 | err | 000b0 | `LDG.E.STRONG.SYS R0, [R6.64+0x8]` | `LD.E R0, [R6.64], 0x2, R0` | refused | - |  | no form in the machine file |
| 2 | err | 000c0 | `ISETP.NE.AND P0, PT, R0, RZ, PT` | no form matches its text | refused | - |  | no form in the machine file |
| 2 | err | 000d0 | `@!P0 BRA 0xf0` | `@!P0 BRA 0x10` | refused | - |  | a form matches its text and places none of an operand |
| 2 | err | 000e0 | `BPT.TRAP 0x1` | no form matches its text | refused | - |  | no form in the machine file |
| 2 | err | 000f0 | `STG.E.STRONG.SYS [R4.64+0x4], RZ` | no form matches its text | refused | - |  | no form in the machine file |
| 2 | err |  |  |  |  |  | `candidate 1, a trap in place` | the machine file contains no form for the trap, and it cannot be written yet |
| 2 | err |  |  |  |  |  | `candidate 2, a branch to a handler` | sass.krs writes no error or label_error form |
| 3 | not | 00110 | `LDG.E.STRONG.SYS R0, [R6.64]` | `LD.E R0, [R6.64], 0x0, R0` | refused | - |  | no form in the machine file |
| 3 | not | 00120 | `LOP3.LUT R9, RZ, R0, RZ, 0x33, !PT` | no form matches its text | refused | - |  | no form in the machine file |
| 3 | not | 00130 | `STG.E.STRONG.SYS [R4.64+0x8], R9` | no form matches its text | refused | - |  | no form in the machine file |
| 3 | not |  |  |  |  |  | `word_not` | sass.krs writes no form for it |
| 4 | bitand | 00150 | `LDG.E.STRONG.SYS R0, [R6.64+0x4]` | `LD.E R0, [R6.64], 0x1, R0` | refused | - |  | no form in the machine file |
| 4 | bitand | 00160 | `LDG.E.STRONG.SYS R9, [R6.64]` | `LD.E R9, [R6.64], 0x0, R0` | refused | - |  | no form in the machine file |
| 4 | bitand | 00170 | `LOP3.LUT R9, R0, R9, RZ, 0xc0, !PT` | no form matches its text | refused | - |  | no form in the machine file |
| 4 | bitand | 00180 | `STG.E.STRONG.SYS [R4.64+0xc], R9` | no form matches its text | refused | - |  | no form in the machine file |
| 4 | bitand |  |  |  |  |  | `word_bitand` | sass.krs writes no form for it |
| 5 | bitor | 001a0 | `LDG.E.STRONG.SYS R0, [R6.64+0x4]` | `LD.E R0, [R6.64], 0x1, R0` | refused | - |  | no form in the machine file |
| 5 | bitor | 001b0 | `LDG.E.STRONG.SYS R9, [R6.64]` | `LD.E R9, [R6.64], 0x0, R0` | refused | - |  | no form in the machine file |
| 5 | bitor | 001c0 | `LOP3.LUT R9, R0, R9, RZ, 0xfc, !PT` | no form matches its text | refused | - |  | no form in the machine file |
| 5 | bitor | 001d0 | `STG.E.STRONG.SYS [R4.64+0x10], R9` | no form matches its text | refused | - |  | no form in the machine file |
| 5 | bitor |  |  |  |  |  | `word_bitor` | sass.krs writes no form for it |
| 6 | bitxor | 001f0 | `LDG.E.STRONG.SYS R0, [R6.64+0x4]` | `LD.E R0, [R6.64], 0x1, R0` | refused | - |  | no form in the machine file |
| 6 | bitxor | 00200 | `LDG.E.STRONG.SYS R9, [R6.64]` | `LD.E R9, [R6.64], 0x0, R0` | refused | - |  | no form in the machine file |
| 6 | bitxor | 00210 | `LOP3.LUT R9, R0, R9, RZ, 0x3c, !PT` | no form matches its text | refused | - |  | no form in the machine file |
| 6 | bitxor | 00220 | `STG.E.STRONG.SYS [R4.64+0x14], R9` | no form matches its text | refused | - |  | no form in the machine file |
| 6 | bitxor |  |  |  |  |  | `word_bitxor` | sass.krs writes no form for it |
| 7 | nand | 00240 | `LDG.E.STRONG.SYS R0, [R6.64+0x4]` | `LD.E R0, [R6.64], 0x1, R0` | refused | - |  | no form in the machine file |
| 7 | nand | 00250 | `LDG.E.STRONG.SYS R9, [R6.64]` | `LD.E R9, [R6.64], 0x0, R0` | refused | - |  | no form in the machine file |
| 7 | nand | 00260 | `LOP3.LUT R0, R0, R9, RZ, 0xc0, !PT` | no form matches its text | refused | - |  | no form in the machine file |
| 7 | nand | 00270 | `LOP3.LUT R9, RZ, R0, RZ, 0x33, !PT` | no form matches its text | refused | - |  | no form in the machine file |
| 7 | nand | 00280 | `STG.E.STRONG.SYS [R4.64+0x18], R9` | no form matches its text | refused | - |  | no form in the machine file |
| 7 | nand |  |  |  |  |  | `word_nand` | NVIDIA's instruction names too few registers |
| 8 | nor | 002a0 | `LDG.E.STRONG.SYS R0, [R6.64+0x4]` | `LD.E R0, [R6.64], 0x1, R0` | refused | - |  | no form in the machine file |
| 8 | nor | 002b0 | `LDG.E.STRONG.SYS R9, [R6.64]` | `LD.E R9, [R6.64], 0x0, R0` | refused | - |  | no form in the machine file |
| 8 | nor | 002c0 | `LOP3.LUT R0, R0, R9, RZ, 0xfc, !PT` | no form matches its text | refused | - |  | no form in the machine file |
| 8 | nor | 002d0 | `LOP3.LUT R9, RZ, R0, RZ, 0x33, !PT` | no form matches its text | refused | - |  | no form in the machine file |
| 8 | nor | 002e0 | `STG.E.STRONG.SYS [R4.64+0x1c], R9` | no form matches its text | refused | - |  | no form in the machine file |
| 8 | nor |  |  |  |  |  | `word_nor` | NVIDIA's instruction names too few registers |
| 9 | mov | 00300 | `LDG.E.STRONG.SYS R9, [R6.64]` | `LD.E R9, [R6.64], 0x0, R0` | refused | - |  | no form in the machine file |
| 9 | mov | 00310 | `STG.E.STRONG.SYS [R4.64+0x20], R9` | no form matches its text | refused | - |  | no form in the machine file |
| 9 | mov |  |  |  |  |  | `candidate 1, the passage, no instruction` | none: NVIDIA's block is the passage |
| 9 | mov |  |  |  |  |  | `candidate 2, word_copy` | sass.krs writes no word_copy form |
| 10 | shl | 00330 | `LDG.E.STRONG.SYS R0, [R6.64+0x4]` | `LD.E R0, [R6.64], 0x1, R0` | refused | - |  | no form in the machine file |
| 10 | shl | 00340 | `LDG.E.STRONG.SYS R9, [R6.64]` | `LD.E R9, [R6.64], 0x0, R0` | refused | - |  | no form in the machine file |
| 10 | shl | 00350 | `SHF.L.W.U32 R9, R9, R0, RZ` | `ISHF R9, R9, R0` | refused | - |  | no form in the machine file |
| 10 | shl | 00360 | `STG.E.STRONG.SYS [R4.64+0x24], R9` | no form matches its text | refused | - |  | no form in the machine file |
| 10 | shl | 00350 | `SHF.L.W.U32 R9, R9, R0, RZ` |  |  |  | `word_shl: ISHF R9, R9, R0` | none, leaves in NVIDIA's order; NVIDIA's carries .L .W .U32 and ours does not |
| 11 | shr | 00380 | `LDG.E.STRONG.SYS R0, [R6.64+0x4]` | `LD.E R0, [R6.64], 0x1, R0` | refused | - |  | no form in the machine file |
| 11 | shr | 00390 | `LDG.E.STRONG.SYS R9, [R6.64]` | `LD.E R9, [R6.64], 0x0, R0` | refused | - |  | no form in the machine file |
| 11 | shr | 003a0 | `SHF.R.W.U32.HI R9, RZ, R0, R9` | no form matches its text | refused | - |  | no form in the machine file |
| 11 | shr | 003b0 | `STG.E.STRONG.SYS [R4.64+0x28], R9` | no form matches its text | refused | - |  | no form in the machine file |
| 11 | shr | 003a0 | `SHF.R.W.U32.HI R9, RZ, R0, R9` |  |  |  | `word_shr: ISHF.U32 R9, R9, R0` | operation bits apart; NVIDIA's carries .R .W .HI and ours does not; apart at 13 bits |
| 12 | asr | 003d0 | `LDG.E.STRONG.SYS R0, [R6.64+0x4]` | `LD.E R0, [R6.64], 0x1, R0` | refused | - |  | no form in the machine file |
| 12 | asr | 003e0 | `LDG.E.STRONG.SYS R9, [R6.64]` | `LD.E R9, [R6.64], 0x0, R0` | refused | - |  | no form in the machine file |
| 12 | asr | 003f0 | `SHF.R.W.S32.HI R9, RZ, R0, R9` | no form matches its text | refused | - |  | no form in the machine file |
| 12 | asr | 00400 | `STG.E.STRONG.SYS [R4.64+0x2c], R9` | no form matches its text | refused | - |  | no form in the machine file |
| 12 | asr |  |  |  |  |  | `signed_word_shr` | sass.krs writes no form for it |
| 13 | rol | 00420 | `LDG.E.STRONG.SYS R0, [R6.64+0x4]` | `LD.E R0, [R6.64], 0x1, R0` | refused | - |  | no form in the machine file |
| 13 | rol | 00430 | `LDG.E.STRONG.SYS R9, [R6.64]` | `LD.E R9, [R6.64], 0x0, R0` | refused | - |  | no form in the machine file |
| 13 | rol | 00440 | `LOP3.LUT P0, R0, R0, 0x1f, RZ, 0xc0, !PT` | no form matches its text | refused | - |  | no form in the machine file |
| 13 | rol | 00450 | `@P0 SHF.L.W.U32.HI R9, R9, R0, R9` | no form matches its text | refused | - |  | no form in the machine file |
| 13 | rol | 00460 | `STG.E.STRONG.SYS [R4.64+0x30], R9` | no form matches its text | refused | - |  | no form in the machine file |
| 13 | rol |  |  |  |  |  | `word_rol` | sass.krs writes no form for it |
| 14 | ror | 00480 | `LDG.E.STRONG.SYS R0, [R6.64+0x4]` | `LD.E R0, [R6.64], 0x1, R0` | refused | - |  | no form in the machine file |
| 14 | ror | 00490 | `LDG.E.STRONG.SYS R9, [R6.64]` | `LD.E R9, [R6.64], 0x0, R0` | refused | - |  | no form in the machine file |
| 14 | ror | 004a0 | `LOP3.LUT P0, R0, R0, 0x1f, RZ, 0xc0, !PT` | no form matches its text | refused | - |  | no form in the machine file |
| 14 | ror | 004b0 | `@P0 SHF.R.W.U32 R9, R9, R0, R9` | no form matches its text | refused | - |  | no form in the machine file |
| 14 | ror | 004c0 | `STG.E.STRONG.SYS [R4.64+0x34], R9` | no form matches its text | refused | - |  | no form in the machine file |
| 14 | ror |  |  |  |  |  | `word_ror` | sass.krs writes no form for it |
| 15 | add | 004e0 | `LDG.E.STRONG.SYS R0, [R6.64+0x4]` | `LD.E R0, [R6.64], 0x1, R0` | refused | - |  | no form in the machine file |
| 15 | add | 004f0 | `LDG.E.STRONG.SYS R9, [R6.64]` | `LD.E R9, [R6.64], 0x0, R0` | refused | - |  | no form in the machine file |
| 15 | add | 00500 | `IMAD.IADD R9, R0, 0x1, R9` | no form matches its text | refused | - |  | no form in the machine file |
| 15 | add | 00510 | `STG.E.STRONG.SYS [R4.64+0x38], R9` | no form matches its text | refused | - |  | no form in the machine file |
| 15 | add | 00500 | `IMAD.IADD R9, R0, 0x1, R9` |  |  |  | `word_add: IADD3 R9, R0, R9, RZ` | operation bits apart; NVIDIA's carries .IADD and ours does not; apart at 20 bits |
| 16 | sub | 00530 | `LDG.E.STRONG.SYS R0, [R6.64+0x4]` | `LD.E R0, [R6.64], 0x1, R0` | refused | - |  | no form in the machine file |
| 16 | sub | 00540 | `LDG.E.STRONG.SYS R9, [R6.64]` | `LD.E R9, [R6.64], 0x0, R0` | refused | - |  | no form in the machine file |
| 16 | sub | 00550 | `IMAD.IADD R9, R9, 0x1, -R0` | no form matches its text | refused | - |  | no form in the machine file |
| 16 | sub | 00560 | `STG.E.STRONG.SYS [R4.64+0x3c], R9` | no form matches its text | refused | - |  | no form in the machine file |
| 16 | sub | 00550 | `IMAD.IADD R9, R9, 0x1, -R0` |  |  |  | `word_sub: IADD R9, R9, -R0` | operation bits apart; NVIDIA's carries .IADD and ours does not; apart at 25 bits |
| 17 | mul | 00580 | `LDG.E.STRONG.SYS R0, [R6.64+0x4]` | `LD.E R0, [R6.64], 0x1, R0` | refused | - |  | no form in the machine file |
| 17 | mul | 00590 | `LDG.E.STRONG.SYS R9, [R6.64]` | `LD.E R9, [R6.64], 0x0, R0` | refused | - |  | no form in the machine file |
| 17 | mul | 005a0 | `IMAD R9, R0, R9, RZ` | no form matches its text | refused | - |  | no form in the machine file |
| 17 | mul | 005b0 | `STG.E.STRONG.SYS [R4.64+0x40], R9` | no form matches its text | refused | - |  | no form in the machine file |
| 17 | mul | 005a0 | `IMAD R9, R0, R9, RZ` |  |  |  | `word_mul: IMUL R9, R0, R9` | operation bits apart; apart at 1 bits |
| 18 | bra | 005d0 | `LDG.E.STRONG.SYS R0, [R6.64+0x8]` | `LD.E R0, [R6.64], 0x2, R0` | refused | - |  | no form in the machine file |
| 18 | bra | 005e0 | `ISETP.NE.AND P0, PT, R0, RZ, PT` | no form matches its text | refused | - |  | no form in the machine file |
| 18 | bra | 005f0 | `@!P0 BRA 0x690` | `@!P0 BRA 0x90` | refused | - |  | a form matches its text and places none of an operand |
| 18 | bra | 00600 | `IMAD.MOV.U32 R9, RZ, RZ, 0x1` | no form matches its text | refused | - |  | no form in the machine file |
| 18 | bra | 00610 | `IMAD.MOV.U32 R11, RZ, RZ, 0x2` | no form matches its text | refused | - |  | no form in the machine file |
| 18 | bra | 00620 | `IMAD.MOV.U32 R13, RZ, RZ, 0x3` | no form matches its text | refused | - |  | no form in the machine file |
| 18 | bra | 00630 | `STG.E.STRONG.SYS [R4.64+0x44], R9` | no form matches its text | refused | - |  | no form in the machine file |
| 18 | bra | 00640 | `IMAD.MOV.U32 R15, RZ, RZ, 0x4` | no form matches its text | refused | - |  | no form in the machine file |
| 18 | bra | 00650 | `STG.E.STRONG.SYS [R4.64+0x44], R11` | no form matches its text | refused | - |  | no form in the machine file |
| 18 | bra | 00660 | `STG.E.STRONG.SYS [R4.64+0x44], R13` | no form matches its text | refused | - |  | no form in the machine file |
| 18 | bra | 00670 | `STG.E.STRONG.SYS [R4.64+0x44], R15` | no form matches its text | refused | - |  | no form in the machine file |
| 18 | bra | 00680 | `BRA 0x700` | `BRA 0x70` | refused | - |  | a form matches its text and places none of an operand |
| 18 | bra | 00690 | `IMAD.MOV.U32 R9, RZ, RZ, 0x5` | no form matches its text | refused | - |  | no form in the machine file |
| 18 | bra | 006a0 | `IMAD.MOV.U32 R11, RZ, RZ, 0x6` | no form matches its text | refused | - |  | no form in the machine file |
| 18 | bra | 006b0 | `IMAD.MOV.U32 R13, RZ, RZ, 0x7` | no form matches its text | refused | - |  | no form in the machine file |
| 18 | bra | 006c0 | `STG.E.STRONG.SYS [R4.64+0x44], R9` | no form matches its text | refused | - |  | no form in the machine file |
| 18 | bra | 006d0 | `STG.E.STRONG.SYS [R4.64+0x44], R11` | no form matches its text | refused | - |  | no form in the machine file |
| 18 | bra | 006e0 | `STG.E.STRONG.SYS [R4.64+0x44], R13` | no form matches its text | refused | - |  | no form in the machine file |
| 18 | bra | 006f0 | `STG.E.STRONG.SYS [R4.64+0x44], RZ` | no form matches its text | refused | - |  | no form in the machine file |
| 18 | bra |  |  |  |  |  | `no word; the alphabet web writes it jcc(ones left)` | no word |
| 19 | jcc | 00710 | `LDG.E.STRONG.SYS R0, [R6.64+0x8]` | `LD.E R0, [R6.64], 0x2, R0` | refused | - |  | no form in the machine file |
| 19 | jcc | 00720 | `ISETP.NE.AND P0, PT, R0, RZ, PT` | no form matches its text | refused | - |  | no form in the machine file |
| 19 | jcc | 00730 | `@P0 BRA 0x7c0` | `@P0 BRA 0x80` | refused | - |  | a form matches its text and places none of an operand |
| 19 | jcc | 00740 | `IMAD.MOV.U32 R9, RZ, RZ, 0x1` | no form matches its text | refused | - |  | no form in the machine file |
| 19 | jcc | 00750 | `IMAD.MOV.U32 R11, RZ, RZ, 0x2` | no form matches its text | refused | - |  | no form in the machine file |
| 19 | jcc | 00760 | `IMAD.MOV.U32 R13, RZ, RZ, 0x3` | no form matches its text | refused | - |  | no form in the machine file |
| 19 | jcc | 00770 | `STG.E.STRONG.SYS [R4.64+0x48], R9` | no form matches its text | refused | - |  | no form in the machine file |
| 19 | jcc | 00780 | `STG.E.STRONG.SYS [R4.64+0x48], R11` | no form matches its text | refused | - |  | no form in the machine file |
| 19 | jcc | 00790 | `STG.E.STRONG.SYS [R4.64+0x48], R13` | no form matches its text | refused | - |  | no form in the machine file |
| 19 | jcc | 007a0 | `LDG.E.STRONG.SYS R7, [R6.64]` | `LD.E R7, [R6.64], 0x0, R0` | refused | - |  | no form in the machine file |
| 19 | jcc | 007b0 | `STG.E.STRONG.SYS [R4.64+0x48], R7` | no form matches its text | refused | - |  | no form in the machine file |
| 19 | jcc | 00730 | `@P0 BRA 0x7c0` |  |  |  | `loop_back_if on P0: does not assemble` | does not assemble |

## Bits apart

Each instruction whose operation bits are apart from NVIDIA's, both encodings bit by bit with bit 127 first under each byte's top bit; `^` marks an operation bit apart and `.` a scheduler bit apart.

Block 2, err, `@!P0 BRA 0xf0`, our assembler

```
         127      119      111      103      95       87       79       71       63       55       47       39       31       23       15       7        
NVIDIA   00000000 00001111 11101010 00000000 00000011 10000000 00000000 00000000 00000000 00000000 00000000 00010000 00000000 00000000 10001001 01000111
the form 00000011 11111111 11011110 00000000 00000011 10000000 00000000 00000000 00000000 00000000 00000000 00000000 00000000 00000000 01111001 01000111
               .. ....       .. .                                                                              ^                       ^^^^             
```

Block 11, shr, `SHF.R.W.U32.HI R9, RZ, R0, R9`, word_shr: ISHF.U32 R9, R9, R0

```
         127      119      111      103      95       87       79       71       63       55       47       39       31       23       15       7        
NVIDIA   00000000 01001111 11001010 00000000 00000000 00000001 00011110 00001001 00000000 00000000 00000000 00000000 11111111 00001001 01110010 00011001
ours     00000000 01001111 11000100 00000000 00000000 00000000 00011110 11111111 00000000 00000000 00000000 00000000 00001001 00001001 01110010 00011001
                               ...                           ^          ^^^^ ^^                                      ^^^^ ^^                            
```

Block 15, add, `IMAD.IADD R9, R0, 0x1, R9`, word_add: IADD3 R9, R0, R9, RZ

```
         127      119      111      103      95       87       79       71       63       55       47       39       31       23       15       7        
NVIDIA   00000000 01001111 11001010 00000000 00000111 10001110 00000010 00001001 00000000 00000000 00000000 00000001 00000000 00001001 01111000 00100100
ours     00000000 01001111 11001010 00000000 00000111 11111111 11100000 11111111 00000000 00000000 00000000 00001001 00000000 00001001 01110010 00010000
                                                       ^^^   ^ ^^^   ^  ^^^^ ^^                                 ^                          ^ ^    ^^ ^  
```

Block 16, sub, `IMAD.IADD R9, R9, 0x1, -R0`, word_sub: IADD R9, R9, -R0

```
         127      119      111      103      95       87       79       71       63       55       47       39       31       23       15       7        
NVIDIA   00000000 01001111 11001010 00000000 00000111 10001110 00001010 00000000 00000000 00000000 00000000 00000001 00001001 00001001 01111000 00100100
ours     00000000 01001111 11001010 00000000 00000111 11111111 11100000 11111111 10000000 00000000 00000001 00000000 00001001 00001001 01110010 00010000
                                                       ^^^   ^ ^^^ ^ ^  ^^^^^^^^ ^                        ^        ^                       ^ ^    ^^ ^  
```

Block 17, mul, `IMAD R9, R0, R9, RZ`, word_mul: IMUL R9, R0, R9

```
         127      119      111      103      95       87       79       71       63       55       47       39       31       23       15       7        
NVIDIA   00000000 01001111 11001010 00000000 00000111 10001110 00000010 11111111 00000000 00000000 00000000 00001001 00000000 00001001 01110010 00100100
ours     00000000 00001111 11001100 00000000 00000111 10001110 00000000 11111111 00000000 00000000 00000000 00001001 00000000 00001001 01110010 00100100
                   .            ..                                   ^                                                                                  
```

Block 18, bra, `@!P0 BRA 0x690`, our assembler

```
         127      119      111      103      95       87       79       71       63       55       47       39       31       23       15       7        
NVIDIA   00000000 00001111 11101010 00000000 00000011 10000000 00000000 00000000 00000000 00000000 00000000 10010000 00000000 00000000 10001001 01000111
the form 00000011 11111111 11011110 00000000 00000011 10000000 00000000 00000000 00000000 00000000 00000000 00000000 00000000 00000000 01111001 01000111
               .. ....       .. .                                                                           ^  ^                       ^^^^             
```

Block 18, bra, `BRA 0x700`, our assembler

```
         127      119      111      103      95       87       79       71       63       55       47       39       31       23       15       7        
NVIDIA   00000000 00001111 11101010 00000000 00000011 10000000 00000000 00000000 00000000 00000000 00000000 01110000 00000000 00000000 01111001 01000111
the form 00000011 11111111 11011110 00000000 00000011 10000000 00000000 00000000 00000000 00000000 00000000 00000000 00000000 00000000 01111001 01000111
               .. ....       .. .                                                                            ^^^                                        
```

Block 19, jcc, `@P0 BRA 0x7c0`, our assembler

```
         127      119      111      103      95       87       79       71       63       55       47       39       31       23       15       7        
NVIDIA   00000000 00001111 11101010 00000000 00000011 10000000 00000000 00000000 00000000 00000000 00000000 10000000 00000000 00000000 00001001 01000111
the form 00000011 11111111 11011110 00000000 00000011 10000000 00000000 00000000 00000000 00000000 00000000 00000000 00000000 00000000 01111001 01000111
               .. ....       .. .                                                                           ^                           ^^^             
```
