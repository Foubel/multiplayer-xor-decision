# From the paper to Lean

All names in the table are in the [public theorem census](tools/roots.txt). Read [the actual types](verification/dictionary.log) for the selected entry points. The report [checks.log](verification/checks.log) lists transitive axiom dependencies.

| Article | Formal statements | Main sources |
|---|---|---|
| §§1–2, observable decision | `XG.Ref.answer`, `XG.Ref.decision`, `XG.Ref.scores_eq` | [ObsAnswer](src/ObsAnswer.lean), [ObsBridge](src/ObsBridge.lean) |
| §§1–2, arbitrary positive laws and quantum models | `XG.complete`, `XG.Cyclic.main`, `XG.Cyclic.POVM.dilation` | [Complete](src/Complete.lean), [CycMain](src/CycMain.lean), [CycDilation](src/CycDilation.lean) |
| §2, central sign and refutation | `XG.BWH.criterion`, `XG.BWH.gap_sharp` | [BWHGroup](src/BWHGroup.lean), [BWHCancel](src/BWHCancel.lean), [BWHDecision](src/BWHDecision.lean) |
| §§2, 4–6, simultaneous lifting and intrinsic depth | `XG.lifting`, `XG.MW.lift_gamma`, `XG.MW.lattice_gamma`, `XG.MW.section10` | [XorMain](src/XorMain.lean), [Pointed](src/Pointed.lean), [MagnusWitt](src/MagnusWitt.lean) |
| §3, polynomial lifting and Gram matrix | `XG.RatPoly.lift_sign`, `XG.RatPoly.gram_iff` | [CostLift](src/CostLift.lean), [CostGram](src/CostGram.lean), [CycGram](src/CycGram.lean), [CycMod](src/CycMod.lean) |
| §3, local size | `XG.Size.card_cong`, `XG.Cyclic.bounded_iff` | [SizeCong](src/SizeCong.lean), [CycMain](src/CycMain.lean) |
| §3, fixed-arity bit cost | `XG.RatPoly.Compile.fixed_program`, `XG.Cyclic.Compile.fixed_program` | [BareFixed](src/BareFixed.lean), [CycBinary](src/CycBinary.lean), [CostRAMPolynomial](src/CostRAMPolynomial.lean) |
| §3, Turing machines | `XG.Stream.binary_machine`, `XG.Stream.cyclic_machine`, `XG.FinalControl.all_games` | [TapeBitGames](src/TapeBitGames.lean), [FinalControl](src/FinalControl.lean) |
| §§4–6, local and simultaneous corrections | `XG.Grid.corrections`, `XG.Grid.transfer_depth`, `XG.Grid.primrec_bound` | [GridCorrection](src/GridCorrection.lean), [ConeSemi](src/ConeSemi.lean), [ConeStage](src/ConeStage.lean), [ConeRead](src/ConeRead.lean), [ConeCost](src/ConeCost.lean) |
| §6, failure for arbitrary word maps | `XG.MW.Bad.counterexample` | [MagBad](src/MagBad.lean), [MagBadWords](src/MagBadWords.lean) |
| §7, Cayley games | `XG.Cayley.classification`, `XG.Cayley.class_two`, `XG.Cayley.integral`, `XG.Cayley.quantum` | [CayClassification](src/CayClassification.lean), [CayGame](src/CayGame.lean) |
| Appendix A, homology and filling | `XG.SimpOps.c1`, `XG.SimpOps.C2`, `XG.SimpOps.fill`, `XG.Grid.fillTable` | [ChainC1](src/ChainC1.lean), [Cone](src/Cone.lean), [ConeComplete](src/ConeComplete.lean) |

## Scope of the correspondence

- The observable theorem uses uniform rows and a nonempty table. The other interfaces accept a positive real law. Zero-weight rows must be removed using the supplied support. The legal strings require a nonempty table. The natural code accepts an empty table by convention.
- The alphabet size is implicit on the wire. Renaming or adding unused questions preserves the answer. A machine is quantified before the input. The fixed-arity cost constants and program may depend on the player count.
- The exponent lattice is over the integers. The formal lower central result for pointed substitutions includes erasure. It gives no theorem about partial quantum clauses. The source name `section10` denotes the subgroup conclusion of Theorem 3 in this paper.
- Degree two decides Cayley refutation parity. The exact integer computation in `integral` is for the class-two lattice. The discussion of Tang's base-letter convention is a mathematical comparison.
- The proof in print sometimes uses equivalent arguments. In particular the matrix program avoids Smith reduction. The layer-by-layer alternative, the tape cost simulation, the prose and the shell wrappers are outside the certificate.

To inspect a dependency path, run `python3 -B tools/trace.py XG.Ref.answer XG.lifting`. The [elaborated graph](verification/graph.tsv) documents dependencies. Kernel replay checks the terms.
