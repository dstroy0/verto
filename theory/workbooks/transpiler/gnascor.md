# gnascor

**Purpose:** The semantic relational language of the compiler, part by part. The parts are:
- the file types of its two faces;
- the coherence state that it computes in place of mechanical operations;
- the mnemonics that a branch pair resolves to, and the state physics that those mnemonics obey;
- the transpiler mnemonics that name its forms.

**Scope:** the language and its two faces, `.g` high order and `.gsm` assembly. The query protocol with which it asks a host is in [gnascor_protocol.md](https://github.com/dstroy0/LStar/blob/main/theory/workbooks/Lstar_protocol/gnascor_protocol.md) of LStar, and so are the types of the k-files.

**Status:** Draft. Each table below is firm enough to write against, and nothing in it ran yet.

## File types

**Compiler semantics.**

| suffix | name | holds |
|---|---|---|
| `.g` | gnascor high order language | semantic plain language, plus the shortcut operators |
| `.gsm` | gnascor assembly language | the same program with the switch thrown |

The high order face writes `a equals something; b equals something; evaluate a is identical to b`, and the shortcut face writes `a=0;b=1; x = a==b`. Both are a true or false answer, and both compile to 2 reads, 1 target and 1 store whatever the language underneath. The two are the same assembly. The reason to keep them apart is enforcement. A block declares its face, and no statement mixes them mid-sentence without an explicit flag, `__gsm__(//code)__gsm__`. A semantic conditional is legal, a gsm semantic conditional is legal, and the switch exists because it gets turned.

## Information is coherence

The principle behind the rest of this, and the reason why the file types carry Kolmogorov's name.

A description at or near its Kolmogorov complexity has no redundancy left in it. Each bit of it carries, and the rest predicts nothing in it. A system at coherence has the same property from the other side. Its parts agree, no part spends to contradict another, and the friction between them is at its floor. Noise costs and carries nothing. Information aligns and carries.

So compression and coherence are one measurement read from two directions, and the language measures the one it can actually put a number on. Friction is observable in every system that exists, in time, compute and latency. A shortest description is not. A measure of alignment and efficiency is a measure of information content. It uses the only instrument for which a foreign host holds still.

The `.kcr`, `.knf` and `.kcs` triple holds the three sides of it. A crystal is information at its complexity, a noise floor is the part that carries nothing, and the construction set reconstructs information. A crystal is one type of information, and not the only type. Anything that needs a rebuild from its primitives takes a `.kcs`. Only the part already at its complexity takes a `.kcr`.

## The coherence state

Computation is a coherence state and not a set of mechanical operations. Host agnosticism follows from that one decision.

The internal architecture of the host does not matter. An LLM, a REST API, a database and a piece of bare-metal hardware are the same thing to it. Each becomes a simple oracle that answers binary questions. The language measures the resonance or the dissonance between those answers. It maps the pattern that results to a stable semantic landscape.

Nothing in the language depends on anything outside its own coherence, and so it scales without bound through a fractal mnemonic structure. Two branches collapse into a mnemonic, those mnemonics pair up to form higher-order states, and complex logic stays human-readable at every layer. A distributed system that processes thousands of variables reports its health, its intent or its blocks in a short string of four-character words.

### The branch pair

| left branch | right branch | pair state | mnemonic | meaning |
|---|---|---|---|---|
| lead (1,0) | void (0,0) | [lead, void] | core | The primary intent persists; the secondary path dissolved. |
| rite (0,1) | lead (1,0) | [rite, lead] | shift | Focus has migrated from the left domain to the right. |
| dual (1,1) | void (0,0) | [dual, void] | echo | An amplified state is sustained without new external input. |
| dual (1,1) | dual (1,1) | [dual, dual] | nexus | Max systemic coherence; both major systems are aligned. |

Each branch is a state, and every state is its two bits. A pair `[ ]` holds two branches at once, and a sequence `< >` holds one state over two cycles.

## Shifts

A shift is not a mechanical memory copy. It is a migration of presence. A state moves from one side of the branch to the other, or a dominant system yields its alignment to its partner. The language shows it as a single state change over two consecutive evaluation cycles.

### Shift mechanics

A shift occurs when a system transitions from an asymmetrical state, 1,0 or 0,1, to its exact mirror image in the next cycle.

- **Shift right, lead to rite.** Presence migrates from the left domain to the right.
- **Shift left, rite to lead.** Presence migrates from the right domain to the left.

### High-order shift mnemonics

A pair of a past state and a present state compresses the transition into a four-character movement mnemonic.

| past (cycle N-1) | present (cycle N) | transition | mnemonic | meaning |
|---|---|---|---|---|
| lead (1,0) | rite (0,1) | 1,0 -> 0,1 | pass (shift right) | The left system passed its execution to the right system. |
| rite (0,1) | lead (1,0) | 0,1 -> 1,0 | back (shift left) | The right system yielded control or returned its state to the primary left system. |

```
[ shift right (pass) ] : cycle 1: (1,0) [lead] ----> cycle 2: (0,1) [rite]
[ shift left  (back) ] : cycle 1: (0,1) [rite] ----> cycle 2: (1,0) [lead]
```

### Structural shifts

Shifts also occur vertically in the tree, where a state broadens into a shared agreement or collapses back into one side.

- **Expansion to the right, rite to dual.** A single right-side presence convinces the left side to join it, and they escalate into a compound state. Mnemonic: join.
- **Collapse to the left, dual to lead.** A coherent compound state loses its right side to cost or to failure. Only the left side stays. Mnemonic: drop.

### A data handoff, in protocol

Two microservices or LLM contexts under query, `@system.A` and `@system.B`:

1. Cycle 1: `@system.A` works inside cost bounds, and `@system.B` is idle. The engine yields lead.
2. Cycle 2: `@system.A` finishes and goes idle, and `@system.B` picks up the task inside cost bounds. The engine yields rite.
3. The coherence engine registers the temporal sequence `<lead, rite>` and outputs pass, a clean uncorrupted shift right.

## Environmental base states

Where address validation and resource cost evaluate states, busy and error are not abstract concepts. They are measurable physical behaviors of a system under load, and the language grounds its basic states in friction, energy loss, synchronization and structural failure.

- **busy, friction or high mass.** Both systems respond and both sit on the edge of the allowed cost threshold. The states are valid and heavy, and they drag the cycle time down.
- **wait, potential or latency.** One system is responsive, and the other lags just enough to stall the branch evaluation with no failure. It is potential in store that waits on synchronization.
- **blok, resistance or wall.** An address is valid and returns a hard structural refusal or max friction. That stops any semantic evaluation across the branch.
- **gray, every state at once.** No ask went to a side yet, and the pair holds no reading. It is any of the states above until an ask comes. It is not void: void is an answer of no, and gray is no answer. The exit from gray is a first observation, fizz. The entry to it is the loss of the ability to ask, fuzz.

```
fuzz -> gray -> fizz <-> fuzz | fizz x> gray x> fuzz <-> fizz preserves atomicity
```

### High-order physics and error mnemonics

Track how an environmental state changes from cycle N-1 to cycle N, and you get a descriptive mnemonic for systemic health.

| past (cycle N-1) | present (cycle N) | transition | mnemonic | meaning |
|---|---|---|---|---|
| any stable state | void (0,0) | stable -> collapse | drop | Total decay. The connection or state dissolved into noise. |
| wait | void (0,0) | latency -> timeout | loss | Timeout or leak. Stored potential evaporated because the system waited too long. |
| busy | blok | friction -> refusal | jamm | System gridlock. High cycle times escalated into a structural lockup. |
| void (0,0) | dual (1,1) | zero -> resonance | sprk | Quantum spark. Instantaneous shift from absolute zero to perfect alignment. |
| any state | blok | state -> refusal | halt | Hard error. An unrecoverable operational boundary was hit; execution stops. |

## The coherence clock

The total state of a system reads as a clean four-character diagnostic stream. A live system that runs the language prints a terminal output that acts as a literal EKG for the architecture.

```
[sprk] -> [dual] -> [busy] -> [pass] -> [rite] -> [jamm] -> [halt]
(Init)   (Aligned) (Heavy)   (Shift)   (Right)   (Lockup)  (Error)
```

## The state-transition matrix

The physics of coherence from cycle N-1 to cycle N. A plot of the base binary pairs beside the environmental friction metrics shows how errors, shifts and steady states resolve into uniform four-character mnemonics.

| past (N-1) | dual (1,1) | lead (1,0) | rite (0,1) | void (0,0) | busy (heavy) | wait (delayed) | blok (refusal) | gray (unasked) |
|---|---|---|---|---|---|---|---|---|
| dual | nexus | drop | sync | drop | sync | sync | halt | fuzz |
| lead | join | core | pass | drop | sync | sync | halt | fuzz |
| rite | join | back | surv | drop | sync | sync | halt | fuzz |
| void | sprk | wake | wake | zero | sync | sync | halt | fuzz |
| busy | sync | sync | sync | drop | drag | sync | jamm | fuzz |
| wait | sync | sync | sync | loss | sync | hold | halt | fuzz |
| blok | sync | sync | sync | drop | sync | sync | dead | fuzz |
| gray | fizz | fizz | fizz | fizz | fizz | fizz | fizz | - |

### How the physics resolves

- **The diagonal, self-preservation.** nexus, core, surv, zero, drag, hold and dead are the static steady states. A system that does not change hums at its baseline energy.
- **The horizontal shift, pass and back.** A move between lead and rite creates an instant directional handoff.
- **The collapses, drop and jamm.** A shift from any active or friction state down to void or blok catches resource leaks, timeouts and gridlocks at once.
- **The intermediates, sync.** The default transition of balance, where a system moves between heavy environmental friction and a pure binary state. sync is a superstate, as gray is. A transition that the table marks sync passes through it. It enters by fuzz with the state that it left, and exits by fizz with the state that it reaches. That locks into the passage the identity that sync needs:

```
fuzz+in -> sync -> fizz+out
[dual] -(fuzz+dual)-> [sync] -(fizz+busy)-> [busy]
```

  A sync cell names no one transition and loses none: its two labels give back exactly each of the transitions that it covers.

## The high-energy transition matrix

dual at max potential is not a stable state. It is energetic and it wants to collapse, discharge or shift, and the language is dynamic because it treats dual as unstable. A system that goes from busy friction directly to dual alignment sheds its friction. The pipes are clear, and the system breaks through a bottleneck into full alignment. Here the generic sync placeholder goes away, and the map shows the exact states in transition.

| past (N-1) | dual (1,1) | lead (1,0) | rite (0,1) | void (0,0) |
|---|---|---|---|---|
| busy (friction) | surg (surge) | vent (vent/bleed) | vent (vent/bleed) | drop |
| wait (lagging) | snap (snap/lock) | lead | rite | loss |
| dual (max) | nexus (sustained) | tilt (tilt left) | tilt (tilt right) | fuse (blown) |

### The unstable physics

- **busy to dual is surg, surge.** The friction clears instantly and the trapped energy floods in. A massive temporary spike in throughput, which will either normalize or blow a fuse.
- **busy to lead or rite is vent.** The system had a bottleneck. It relieved pressure when it dropped one side of the branch, and vented its load down a single operational channel.
- **wait to dual is snap.** One side lagged and created systemic tension. The moment it catches up, the two sides snap into alignment like a closed circuit.
- **dual to lead or rite is tilt.** Because dual is unstable, the system decays to one side as soon as one address takes even a fraction of a cycle longer.
- **dual to void is fuse, a blown fuse.** Max potential collapses instantly to absolute zero with no gradual decay. The system tripped a breaker.

A heavy data operation then reads as a lifecycle:

```
[hold] ----> [snap] ----> [dual] ----> [tilt] ----> [surv]
(Waiting)    (Aligning)   (Peak)       (Decaying)   (Stable right)
```

## The transpiler mnemonics

The language has three sets of mnemonics: the high order language's words (`.g`), the four-character mnemonics a branch pair resolves to, and the transpiler's, below. Each is a relational matrix, and each maps onto the other two directly. A branch then resolves through all three at once, inside one branch or between two.

The transpiler's mnemonics are its word map. A thing takes the name of what it is, by the word that the industry already uses for it. The base words that each reader knows join them: `offset`, `move`, `copy`, `read`, `write`, `only`, `to`, `from`. A core op takes the name that Rust gives it: `add`, `sub`, `mul`, `div`, `neg`, `bitand`, `bitor`, `bitxor`, `shl`, `shr`, and the comparisons `lt`, `le`, `gt`, `ge`, `eq` and `ne`. A name is never apart from the thing it names: the thing is what it means.

Each word is a row of a language table in `src/lng`: `transpiler_lng.tsv`, `gnascor_hol_lng.tsv` or `gnascor_asm_lng.tsv`. `src/lng/lng_check.c` holds each name against what its form does, and each table against the others.

Each word is a morpheme, as a Chinese morpheme is. It carries what the thing is, and what it does where a word can say it. It also carries what else the thing holds: its width, its sign, its space, the condition of the operation. A name is those morphemes in a compound, and in a compound they carry the whole intent of the author. A reader who has the morphemes reads the name back into all that the author meant by it.

Words of three types name each form that the code generator writes (`src/cu/transpiler/rmc/machine_ir_types.h` of orior). A reader reads a name off the matrices below, as a mnemonic off a pair.
- A thing word names what a form acts on. That is a register's class, a space of memory, a part of a word, or a piece of the text around a lane.
- A doing word names what the form does to it: a verb, or a comparison where the form sets a flag.
- A gluing word joins a name to another thing or to a condition.

A cell holds the name that its row and its column give. It holds `-` where the code generator writes no such form. It holds *needed* where the measuring stick (`src/cu/transpiler/vendor_bin_layouts/nvidia/measuring_stick.md` of LStar) writes one that no form gives. It holds `?` where a word is not yet firm.

**Thing words.**

| type | words |
|---|---|
| a register's class | `sign` (a signed byte of -1, 0 or 1), `byte` (8 bits), `signed_byte`, `halfword` (16 bits), `signed_halfword`, `word` (32 bits), `signed_word`, `wide` (64 bits), `signed_wide`, `predicate` |
| a space of memory | `global`, `parameter`, `launch`, `record`, `shared` |
| a part | `low`, `high`, `first`, `middle`, `last`, `left`, `right`, `x`, `y`, `z` |
| the text around a lane | `program`, `unit`, `step`, `lane`, `kernel`, `state`, `loop`, `label`, `error` |
| a bank a lane declares | `file`, `signs`, `out`, `atoms`, `temporaries`, `wides`, `words`, `members`, `predicates`, `states`, `fixed` |
| CUDA's own | `thread`, `block`, `grid`, `idx`, `dim`, `warp`, `size` |

**Doing words.** `set`, `copy`, `add`, `sub`, `borrow`, `mul`, `div`, `bitand`, `bitor`, `bitxor`, `shl`, `shr`, `funnel`, `select`, `neg`, `absolute`, `pack`, `unpack`, `test`, `load`, `store`, `ask`, `cast`, `exit`, `return`, `open`, `body`, `close`, `note`, `declare`, `start`, `next`, `dispatch`, `read`, `back`. The comparisons a test makes: `lt`, `le`, `gt`, `ge`, `eq`, `ne`, and against 0, `zero`, `nonzero` and `negative`. `constant` follows a load the part reads as never written, and `atomic` follows a doing word no other thread can come between.

**Gluing words.** `from`, `if`, `unless`, `and`, `or`. `and` and `or` glue a test to another flag, `test_wide_lt_and`, and `bitand` and `bitor` are the doing words, `word_bitand`.

### Arithmetic: the thing written, by the operation on it

| thing | set | copy | add | sub | borrow | mul | div | bitand | bitor | bitxor | shl, shr | select | neg | absolute |
|---|---|---|---|---|---|---|---|---|---|---|---|---|---|---|
| sign | `sign_set` | - | - | - | - | `sign_mul` | - | - | - | - | - | `sign_select` | `sign_neg` | `sign_absolute` |
| word | `word_set` | `word_copy` | `word_add` | `word_sub` | `word_borrow_read` | `word_mul` | `word_div` | `word_bitand` | `word_bitor` | `word_bitxor` | `word_shl`, `word_shr`, `word_funnel_right` | `word_select` | - | - |
| signed_word | - | - | - | - | - | - | *needed* | - | - | - | `signed_word_shr` | - | - | - |
| wide | - | - | `wide_add` | `wide_sub` | - | `wide_mul`, `wide_mul_word` | `wide_div` | `wide_bitand` | `wide_bitor` | `wide_bitxor` | `wide_shl`, `wide_shr` | `wide_select` | - | - |
| signed_wide | - | - | - | - | - | - | *needed* | - | - | - | `signed_wide_shr` | - | - | - |
| predicate | - | - | - | - | - | - | - | `predicate_bitand` | - | `predicate_bitxor` | - | - | - | - |

`not` is the bitwise not of `~`: `word_not`, `wide_not`. A chain's part follows the doing word: `word_add_first`, `word_add_middle`, `word_add_last`, `word_sub_first`, `word_sub_middle`, `word_sub_last`. The chain that leaves its borrow is `word_sub_first` and `word_sub_middle`, the top limb a `word_sub_middle` too, and `word_borrow_read` reads the borrow it leaves. A `mul`'s part follows it as well: `word_mul_add`, `word_mul_low`, `word_mul_high`, `wide_mul_word_add`.

### Tests: the thing read, by the comparison the flag holds

| thing | lt | le | gt | ge | eq | ne | zero | nonzero | negative |
|---|---|---|---|---|---|---|---|---|---|
| sign | - | - | `test_sign_gt` | - | - | `test_sign_ne` | - | - | - |
| word | `test_word_lt` | `test_word_le` | `test_word_gt` | `test_word_ge` | `test_word_eq` | `test_word_ne` | `test_word_zero` | `test_word_nonzero` | - |
| signed_word | `test_signed_word_lt` | `test_signed_word_le` | `test_signed_word_gt` | `test_signed_word_ge` | - | - | - | - | `test_signed_word_negative` |
| wide | `test_wide_lt` | `test_wide_le` | `test_wide_gt` | `test_wide_ge` | `test_wide_eq` | `test_wide_ne` | `test_wide_zero` | `test_wide_nonzero` | - |
| signed_wide | `test_signed_wide_lt` | `test_signed_wide_le` | `test_signed_wide_gt` | `test_signed_wide_ge` | - | - | - | - | - |

A test glued to another flag by C's `&&` or `||` folds into it: `test_wide_lt_and`, `test_word_nonzero_and`, `test_word_nonzero_or`, `test_wide_nonzero_and`, `test_wide_nonzero_or`.

### Conversions: the thing written, by the thing it is made from

| written | from byte | from signed_byte | from halfword | from signed_halfword | from word | from signed_word | from wide | from two words |
|---|---|---|---|---|---|---|---|---|
| word | `word_from_byte` | `word_from_signed_byte` | `word_from_halfword` | `word_from_signed_halfword` | - | - | `word_from_wide` | - |
| wide | - | - | - | - | `wide_from_word` | `wide_from_signed_word` | - | `wide_pack` |
| two words | - | - | - | - | - | - | `wide_unpack` | - |

A byte or a halfword lives in the low bits of a word. A word made from one extends it as its sign says. A cast takes its scope after it: `cast_global`.

### Memory: the space, by the operation in it

| space | load a word | load a wide | load a word the part reads as never written | store a word | store a wide | ask | add a word, atomic |
|---|---|---|---|---|---|---|---|
| global | `global_load_word` | `global_load_wide` | `global_load_constant_word` | - | `global_store_wide` | `global_load`, `global_atomic` | `global_add_atomic_word` |
| parameter | `parameter_load_word` | `parameter_load_wide` | - | - | - | - | - |
| launch | - | `launch_load_wide` | - | - | - | `launch_load` | - |
| record | - | - | - | `record_store_word` | - | - | - |

A name reads in this order: the space, the doing word, its qualifier and the width, as in `global_load_constant_word`. A load that extends a byte or a halfword to a word takes the narrow thing: `global_load_byte`, `global_load_signed_byte`, `global_load_halfword`, `global_load_signed_halfword`.

### Control: the operation, by the condition glued to it

| doing | always | if | unless |
|---|---|---|---|
| exit | - | `exit_if` | `exit_unless` |
| return | `return` | - | - |
| back to a loop | - | `loop_back_if` | - |
| error | - | `error_if` | `error_open_unless` |
| load a global word | `global_load_word` | `global_load_word_if` | - |
| make a wide from a word | `wide_from_word` | `wide_from_word_if` | - |
| ask | `global_load` | `global_load_if` | - |

A label takes the thing it marks: `label_loop`, `label_error`, `label_error_open`.

### The text around a lane: the thing, by what is done to it

| thing | open | body | close | note |
|---|---|---|---|---|
| program | - | - | - | `program_note` |
| step | - | - | - | `step_note` |
| lane | `lane_open` | `lane_body` | `lane_close` | - |
| kernel | `kernel_open` | - | `kernel_close` | - |
| shared | `shared_open` | - | `shared_close` | - |
| launch | `launch_open` | - | - | - |

A declaration takes the bank it declares: `declare_file`, `declare_signs`, `declare_out`, `declare_atoms`, `declare_temporaries`, `declare_wides`, `declare_members`, `declare_predicates`, `declare_fixed_words`, `declare_fixed_wides`, `declare_fixed_predicates`, `declare_states`. A target that clocks a lane a state at a time takes `state` first: `state_start`, `state_open`, `state_next`, `state_loop`, `state_exit`, `state_dispatch`. `program_unit` is the program resident around the lane.

### CUDA's built-in variables: the variable, by its part

| variable | x | y | z |
|---|---|---|---|
| thread idx | `thread_idx_x` | `thread_idx_y` | `thread_idx_z` |
| block idx | `block_idx_x` | `block_idx_y` | `block_idx_z` |
| block dim | `block_dim_x` | `block_dim_y` | `block_dim_z` |
| grid dim | `grid_dim_x` | `grid_dim_y` | `grid_dim_z` |

`warp_size` is alone, as CUDA names it.

### The high order words: the type, by the operation on it

The words of `.g` are a matrix too. Its rows are the exact types, its columns are the core ops, and a cell holds the transpiler's name for the two. A name in code is a form of the matrices above. A name in italics is a form that they do not have.

| type | `equals` | `add` | `sub` | `mul` | `div` | `rem` | `neg` | `not` | `bitand` | `bitor` | `bitxor` | `shl` | `shr` |
|---|---|---|---|---|---|---|---|---|---|---|---|---|---|
| `u8_t` | *byte_set* | *byte_add* | *byte_sub* | *byte_mul* | *byte_div* | *byte_rem* | *byte_neg* | *byte_not* | *byte_bitand* | *byte_bitor* | *byte_bitxor* | *byte_shl* | *byte_shr* |
| `i8_t` | *byte_set* | *byte_add* | *byte_sub* | *byte_mul* | *signed_byte_div* | *signed_byte_rem* | *byte_neg* | *byte_not* | *byte_bitand* | *byte_bitor* | *byte_bitxor* | *byte_shl* | *signed_byte_shr* |
| `u16_t` | *halfword_set* | *halfword_add* | *halfword_sub* | *halfword_mul* | *halfword_div* | *halfword_rem* | *halfword_neg* | *halfword_not* | *halfword_bitand* | *halfword_bitor* | *halfword_bitxor* | *halfword_shl* | *halfword_shr* |
| `i16_t` | *halfword_set* | *halfword_add* | *halfword_sub* | *halfword_mul* | *signed_halfword_div* | *signed_halfword_rem* | *halfword_neg* | *halfword_not* | *halfword_bitand* | *halfword_bitor* | *halfword_bitxor* | *halfword_shl* | *signed_halfword_shr* |
| `u32_t` | `word_set` | `word_add` | `word_sub` | `word_mul` | `word_div` | *word_rem* | *word_neg* | `word_not` | `word_bitand` | `word_bitor` | `word_bitxor` | `word_shl` | `word_shr` |
| `i32_t` | `word_set` | `word_add` | `word_sub` | `word_mul` | *signed_word_div* | *signed_word_rem* | *word_neg* | `word_not` | `word_bitand` | `word_bitor` | `word_bitxor` | `word_shl` | `signed_word_shr` |
| `u64_t` | *wide_set* | `wide_add` | `wide_sub` | `wide_mul` | `wide_div` | *wide_rem* | *wide_neg* | `wide_not` | `wide_bitand` | `wide_bitor` | `wide_bitxor` | `wide_shl` | `wide_shr` |
| `i64_t` | *wide_set* | `wide_add` | `wide_sub` | `wide_mul` | *signed_wide_div* | *signed_wide_rem* | *wide_neg* | `wide_not` | `wide_bitand` | `wide_bitor` | `wide_bitxor` | `wide_shl` | `signed_wide_shr` |

The tests of `.g`:

| type | `eq` | `ne` | `lt` | `le` | `gt` | `ge` | `unless` |
|---|---|---|---|---|---|---|---|
| `u8_t` | *test_byte_eq* | *test_byte_ne* | *test_byte_lt* | *test_byte_le* | *test_byte_gt* | *test_byte_ge* | *test_byte_zero* |
| `i8_t` | *test_byte_eq* | *test_byte_ne* | *test_signed_byte_lt* | *test_signed_byte_le* | *test_signed_byte_gt* | *test_signed_byte_ge* | *test_byte_zero* |
| `u16_t` | *test_halfword_eq* | *test_halfword_ne* | *test_halfword_lt* | *test_halfword_le* | *test_halfword_gt* | *test_halfword_ge* | *test_halfword_zero* |
| `i16_t` | *test_halfword_eq* | *test_halfword_ne* | *test_signed_halfword_lt* | *test_signed_halfword_le* | *test_signed_halfword_gt* | *test_signed_halfword_ge* | *test_halfword_zero* |
| `u32_t` | `test_word_eq` | `test_word_ne` | `test_word_lt` | `test_word_le` | `test_word_gt` | `test_word_ge` | `test_word_zero` |
| `i32_t` | `test_word_eq` | `test_word_ne` | `test_signed_word_lt` | `test_signed_word_le` | `test_signed_word_gt` | `test_signed_word_ge` | `test_word_zero` |
| `u64_t` | `test_wide_eq` | `test_wide_ne` | `test_wide_lt` | `test_wide_le` | `test_wide_gt` | `test_wide_ge` | `test_wide_zero` |
| `i64_t` | `test_wide_eq` | `test_wide_ne` | `test_signed_wide_lt` | `test_signed_wide_le` | `test_signed_wide_gt` | `test_signed_wide_ge` | `test_wide_zero` |

- **A cell of `.g` is a cell of the transpiler.** The type gives the thing, and the core op gives the operation on it. No two types give one thing, and no two core ops give one operation.
- **The sign stays with the type.** The name `word_add` serves `u32_t` and `i32_t`, since an operation that writes the same for either sign takes no sign. The pair of the type and the core op still tells the two apart, as the pair does under a mnemonic.
- **The plain `=`** is `equals`, and it crosses to `set`.
- **A compound assignment** is a core op of its own, such as `add_assign`. Its name in the table of the transpiler is the same, and the matrix shows only the operation in it.
- **The `!x`** is `unless` in both sets. Its anchor is `zero`, and so its test has the name of `zero`.

### How the three sets map

A transition of the branch pair does one of two things to each side: it keeps the bit, or it turns it. The two are `set` and `not` of the transpiler, and `equals` and `not` of `.g`.

| side | mnemonic | transpiler | `.g` |
|---|---|---|---|
| the bit stays | `=` | `set` | `equals` |
| the bit turns | `0` or `1` | `not` | `not` |

From each of the four states with bits, the four pairs of these words reach the four states, each once. A transition is then the state it leaves and a pair of words, in either of the other two sets. `theory/lng/Lng/aligned.lean` proves each of the three maps, and that the two ways around give the same words.

The proof covers the 16 transitions between states with bits. The states busy, wait, blok and gray have no bit, and so their transitions have no words in the other two sets. They are open.

### Compounds

A bridge word is a word of the transpiler, or a compound of them. `compound_lng.tsv` has the compounds that a whole program needs, and each part of one is a word of `transpiler_lng.tsv`. The key of a flavor is a compound too.

| compound | what it names |
|---|---|
| `step_note` | a comment up to the end of its line |
| `program_note` | a comment with a sign at each end, which can take more lines |
| `declare_constant` | a name whose value does not change |
| `address_constant` | an argument that stays the same array |
| `declare_temporary` | a variable that the author wants close to the processor |
| `file_unit` | a function that its own file alone can call |
| `global_unit` | a function that another file can call |
| `unit_copy` | a function that the author wants in the place of its call |
| `loop_next` | a loop with a start, a test and a step, and with variables of its own |
| `value_set_read` | the value that an assignment gives |
| `value_read_set` | the value of a variable before the step that changes it |
| `words_size` | how many elements an array has, or how many rows |
| `declare_file` | a variable outside the functions, which each of them has |
| `error_exit` | the end of a run as a failure |
| `program_exit` | the end of a run with a status |

### How the words resolve

- **A thing word comes first.** The name of a form is the thing that it writes, and then what it does to it, `word_add`. The space comes first for memory, `global_load_word`, and the thing marked first for the text around a lane, `lane_open`.
- **Control comes first.** `exit` and `return` lead a name, `exit_if`, and so does a cast, `cast_global`, and a declaration, `declare_file`.
- **A test comes first where it sets a flag.** `test` is the doing word, then the thing it reads and the comparison the flag holds, `test_signed_word_lt`.
- **Gluing words come last or between.** `from` is between the thing written and the thing that it comes from. `if` and `unless` end the name of an operation under a flag. `and` and `or` end a test folded into another.
- **Sign goes before the width it signs.** `signed_word` and `signed_wide` are things of their own. `word` and `wide` with no sign before them have no sign. A doing word that writes the same for either sign takes no sign, `wide_add`.
- **A part follows what it is a part of.** `word_add_first`, `word_mul_low`, `thread_idx_x`.

## Open

1. **The baseline has no key.** A bound is relative to the baseline, and nothing says what the baseline is per. Per host is coarse enough to carry signal, and too coarse to remember a preference part by part. Per part and operator is the key that `.kdm` already uses. It splits the samples so fine that each one is noise. A chain clears the noise floor. Thus a per-part baseline has to come from chains. Nobody measured the chain length that makes one usable.

2. **A shift does not trigger an address change.** Nobody decided whether a pass should switch the primary communication channel to the right address on its own. The engine does neither today.

3. **Error transitions have names and no definitions.** jamm, halt and fuse have mnemonics and no defined recovery path. What a program does when a branch yields one is open. So is the mnemonic for a shift that collapses into void by accident.

4. **The matrices come by hand, sync is a catch-all, and the situation decides a label.** A person assigned each 0,1 pair in both tables above by a reading, and nothing generated them. `utils/maint/engine/order_check.py` of LStar reads both tables out of this file and counts them. Of 49 transitions in the first, 12 resolve to a unique name, and sync covers 22. Of the rest, drop covers 6, halt 5, join and wake 2 each. The second table is 8 of 12 unique, and vent and tilt cover 2 each.

   A name that covers many transitions is a choice. It is a defect where the name is all that a branch gets. The transitions under it then go away, and no later reading brings them back. The cost bound follows the opposite rule: an address that is not there, a false qualifier and a timeout all read 0. What separates them survives in the baseline, and not in the bit. Each name above that covers more than one transition owes an answer: where do its distinctions stay? sync at 22 owes the most.

   The answer is the pair. A transition is the state it left and the state it reached, and a name is a label read off that pair. With its pair, a transition under sync is still each one of the 22. A label lost or shared costs nothing that a branch can read.

   Check 13 in `order_check.py` proves what a label can still get wrong, from the two tables alone. Both tables name 12 transitions. 3 agree, and the second names 7 where the first says sync. 2 have different names:
   - dual to lead is drop in the first and tilt in the second;
   - dual to void is drop in the first and fuse in the second.

   Read from the other side of the branch, with lead and rite in each other's place. Three transitions then read otherwise in the first table:
   - dual to lead is drop where dual to rite is sync;
   - lead to lead is core where rite to rite is surv;
   - lead to rite is pass where rite to lead is back. That is the directional handoff that the first table describes.

   The situation of the reading decides a label, and never once for each situation. Two names for one pair are two candidates. The asks that read the transition choose between them as the gate chooses an arrangement. A bit excludes what does not hold, and a magnitude ranks the survivors. A choice that survives one situation is no answer for another.

   The protocol already carries what separates them. A side that reads 0 carries why (QueryType in `src/cu/transpiler/lstar/protocol/query/query_put.h` of LStar). It is past its bound, not satisfied, or ended.

   The transition dual to lead is tilt where the right side came in past its bound by a fraction of a cycle. That is the decay that this document describes. It is drop where the side did not answer at all. It is also drop where the side came in past the bound by the measure of a timeout.

   The transition dual to void reads the same way between fuse and drop. Both sides go at once with no decay, against a collapse through a timeout. A measure against the baseline in `.knf` sets where the line falls between a fraction and a timeout. Nobody writes it in.

   core and surv stay apart only where the side of the reading leaves a mark, and only the part can say. `utils/test/src/cu/transpiler/lstar/protocol/branch_side_check.c` of LStar puts two branches with the same work through the known order. The branch asked first changes each trial. The check solves each pass of each branch on its own, in exact integers. It compares the two at each link by a cross-multiplication of their exact costs. A trial counts once, by which branch is dearer in more of its comparisons.

   On the host, the branch asked first reads dearer in 12 of 29 trials that are not even, with no lean past twice the spread. Make one branch 512 reads dearer at each link. The cheaper then reads cheaper in 46 to 58 of 64 comparisons at each link, from both sides alike. On the host, a steady lead and a steady rite are one state seen from two sides. That holds for the host. A part whose side leaves a mark reads core and surv apart.

5. **A trace gives the state machine, and no syntax says how an operator writes a query loop.** `utils/maint/engine/gnascor_read.py` of LStar reads both tables out of this file.
   It takes a trace of asks a cycle at a time. That is the type and cost of the ask of each side, and the bound. It
   prints the coherence clock: a state each cycle, and one label each transition, decided in its situation.

   A side reads 1 where its ask satisfied inside the bound. The state blok is a side that ended its asker. The state wait is a satisfied side beside one past its bound. The state busy is two satisfied sides, each dearer than any satisfied ask of the baseline cycles of the trace. The states busy and tilt read against the largest satisfied cost of the baseline, and never against a figure written in.

   `--check` holds each rule on traces with known answers. Each of the 49 pairs that the tables name gets a label from its own candidates, in all 256 situations of two sides.

   A read of the tables against real asks says six things about them:

   - The states tilt and wait name one event. The state tilt is the decay of dual when one address takes a fraction longer.
     The state wait is one system that lags just enough to stall, with no failure. Read off asks, a satisfied side
     beside one a fraction late is wait. A dual whose side lags goes dual to wait, labeled sync. The transition dual to
     lead by tilt never arrives.
   - A name is for a state and for a transition. The second table labels wait to lead as lead, and wait to rite as rite.
     The name core is the pair 1,0 in the branch pair table, and lead to lead in the transition table. The name dual is
     the value 2 in the branch pair table, and the pair 1,1 everywhere else.
   - The state void does not separate two sides past the bound from two that did not hold. The type of each ask does.
     The trace keeps it where the state drops it.
   - Two prose rules carry exceptions the tables hold. Any state to blok is halt, and busy to blok is jamm and blok to blok is dead. Any stable state to void is drop, and dual to void is fuse where both sides go at once. The reader follows the tables, and the prose rules read as the defaults they are.
   - dual at max is not a stable state, and the list of static steady states holds dual to dual, nexus.
   - shift, in the branch pair table, has five characters where every other mnemonic has four.

   Doug decides which of these are intentional.

   gray is every state at once: a side not asked, and a pair with no reading. It stops the mnemonic layer from a collapse of a possibility that nobody observed. Only an ask collapses it. The reader reads a side written as - as unasked, and the pair as gray, whatever the other side read. A refusal still reads blok, since a refusal is an answer.

   Into gray from any other state is fuzz, and out of gray to any other state is fizz. A fizz never lands on gray, and gray never FUZZes. gray to gray is neither, and carries no label: the pair is still unasked. Those two exclusions make a trip through gray atomic. A fuzz opens it, one fizz closes it, and no fuzz opens inside another.

   The reader checks that over 500 drawn traces of 40 cycles. Each side comes from satisfied, heavy, not satisfied, late, ended and unasked. One more question is open beside them. Take a slice whose difference at each link sits inside the floor. It reads dual, as "Slicing a chain" has it, or gray, since it says neither branch is cheaper.

   sync passes the same way: fuzz+in into the sync superstate and fizz+out of it, the pair locked into the two labels. The reader prints each sync transition as that passage. `--check` reads back the exact pair of all 3,035 sync passages in its 500 drawn traces, from the labels alone.

   The loop runs on real asks. `utils/maint/engine/gnascor_trace.c` of LStar puts the sides of a scenario to the host through `query_put`. Each side is a run of asks between two reads of the clock that the protocol finds with asks. A side ends satisfied, unsatisfied, late, or not asked. Sixteen unbound satisfied runs give the bound: the largest, plus their spread, plus one step of the clock. A late side goes again until its run passes it.

   `gnascor_read.py --scenario` then holds every state read off the trace to the one its sides imply. `utils/maint/engine/gnascor_scenario.txt` of LStar runs drop, pass, join, a sync passage into wait, loss, fuzz and fizz through gray, fuse and sprk on the host. Every state is as implied (`utils/maint/engine/chain_check.sh` of LStar).

   Nobody started the syntax for a query loop yet.

6. **The forms in italics.** The matrix of the high order words names forms that no matrix of the transpiler has. The *needed* cells are the forms that the measuring stick asks for next.
