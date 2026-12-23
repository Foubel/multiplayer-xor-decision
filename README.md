# Deciding perfect multiplayer XOR games

Contributed by Fouad Belhia • Version 1.0.0 • Lean 4.35.0

[Read the paper](article/XorGeneral.pdf) · [Proof map](PROOF-MAP.md) · [Verification](VERIFICATION.md) · [Contribution and AI use](AI.md)

A referee selects a row and gives each player one question. The players win when the sum of their answers equals the row target. Can they win perfectly?

For **any finite number of players**, one algorithm decides whether the commuting-operator value is one. Every positive instance has a perfect finite-dimensional tensor-product strategy. The results cover XOR and sums modulo a common binary-encoded integer r ≥ 2. They concern explicit full-clause tables. Use only rows of positive weight.

The key theorem lifts simultaneous readings of words in free groups. A depth computed from the number of players alone preserves the full integer relation lattice. No pairwise connectivity is required. In the Cayley family of Tang et al., a refutation exists exactly when a Sylow 2-subgroup is cyclic.

The polynomial bound applies **for each fixed number of players** to a finite program in an explicit bit-cost RAM model. The paper explains its simulation on tapes. The two uniform Turing machine theorems establish termination and correctness. The depth bounds can be enormous, so the programs for small examples use certificate search.

## Start with the statements

- [ObsAnswer.lean](src/ObsAnswer.lean) gives the answer in the observable conventions of [Bene Watts and Helton](https://arxiv.org/abs/2010.16290v2).
- [Complete.lean](src/Complete.lean) and [CycMain.lean](src/CycMain.lean) connect the decision procedures with quantum strategies.
- [MagnusWitt.lean](src/MagnusWitt.lean) gives the lifting and subgroup statements. [CayClassification.lean](src/CayClassification.lean) gives the Cayley test.

## Two games separated by two entries

Each string below gives one player's questions in rows 0 through 3. Both games have target string 0100.

| Player | First game | Second game |
|---|---|---|
| 1 | 0011 | 0011 |
| 2 | 0101 | 0101 |
| 3 | 0110 | 0011 |
| 4 | 0011 | 0011 |

Every local question appears twice. Adding the four target equations therefore rules out a perfect deterministic strategy in either game.

In the first game, players 1–3 share the equal superposition of 000 and 111. Player 4 answers zero. On question zero each of the first three players measures X. On question one they measure −Y, Y and Y respectively. Their joint operator swaps the two basis states with the required sign. In the second game, the sequence of rows 0, 1, 3, 2 has odd target sum and cancels in every reading. Check the phases and the cancellations with Python 3.11 or later.

~~~sh
python3 -B examples/two_games.py
~~~

## Run the Lean examples

Use the pinned toolchain and dependencies. See [the offline build instructions](VERIFICATION.md) if you have a populated Mathlib checkout. For a fresh network-enabled installation with elan, the usual setup is as follows.

~~~sh
lake exe cache get
lake build
lake env lean --run tools/Decide.lean 1 2 2 01 0,1
lake env lean --run tools/Decide.lean --certificate 2 4 2 0001 0,0,1,1 0,1,0,1
lake env lean --run tools/Cyclic.lean --certificate 1 1 1 6 3 0
~~~

Expect YES, NO with a length-four relation, and YES with a two-dimensional model. Arguments are player count, row count, alphabet size, then the target bits and one comma-separated question list per player. Cyclic mode inserts the modulus after alphabet size and uses comma-separated targets. Indices start at zero. The terminal text parsers and printers are wrappers around the Lean functions. The formal wire format is in Section 3 of the paper.

The [tests](tests) include malformed inputs, parity, extraction, tape and dependency checks. [Archived outputs](verification) include the proof terms, allowing independent replay without a Mathlib checkout.

## License

[Apache 2.0](LICENSE) for project code and [CC BY 4.0](article/LICENSE.txt) for the paper. See [NOTICE](NOTICE) for adaptations and third-party material.
