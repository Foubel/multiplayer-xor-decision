import FinalResults

/-! Inspect the actual declarations seen by Lean in the joint import.
This is a dictionary of definitions and types, separate from kernel replay. -/
set_option format.width 110
set_option pp.funBinderTypes true
set_option pp.piBinderTypes true

#eval IO.println "\n=== 1. Data, integral depth and lattice ==="
#print XG.Table
#print XG.Targets
#print XG.Law
#print XG.diff
#print XG.aug
#print XG.deep
#print XG.exponents
#print XG.exactWord
#print XG.deepWord
#print XG.lattice
#print XG.Lifts
#print XG.LatticeEquality
#print XG.score
#print XG.Valid
#print XG.LatticeTest
#print XG.Pointed.Table
#print XG.Pointed.letter
#print XG.Pointed.read
#print XG.Pointed.exactWord
#print XG.Pointed.deepWord
#print XG.Pointed.lattice
#print XG.Pointed.Lifts
#print XG.Pointed.LatticeEquality

#eval IO.println "\n=== 2. Uniform bound ==="
#print XG.coneP
#print XG.coneQ
#print XG.coneA
#print XG.Grid.subsets
#print XG.Grid.blocks
#print XG.Grid.ticks
#print XG.Grid.blockCost
#print XG.Grid.phaseCost
#print XG.Grid.runCost
#print XG.Grid.bound

#eval IO.println "\n=== 3. Commuting models ==="
#print XG.Binary.bit
#print XG.Binary.parity
#print XG.Binary.Large.Model
#print XG.Binary.Large.Model.Positive
#print XG.Binary.Large.Model.Projective
#print XG.Binary.Large.Model.vec
#print XG.Binary.Large.Model.projectiveProb
#print XG.Binary.Large.Model.effectProb
#print XG.Binary.Large.Model.score
#print XG.Binary.Large.outcomes
#print XG.Binary.Large.commutingValue
#print XG.Binary.Large.Effect.outcomes
#print XG.Binary.Large.Effect.commutingValue
#print XG.Cyclic.Algebraic.Model
#print XG.Cyclic.Algebraic.Model.probability
#print XG.Cyclic.Algebraic.score
#print XG.Cyclic.Algebraic.outcomes
#print XG.Cyclic.Algebraic.value

#eval IO.println "\n=== 4. Finite tensor model ==="
#print XG.Binary.Factor.Mat
#print XG.Binary.Factor.Idx
#print XG.Binary.Factor.Hilbert
#print XG.Binary.Factor.lin
#print XG.Binary.Factor.act
#print XG.Binary.Factor.Measurement
#print XG.Binary.Factor.Strategy
#print XG.Binary.Factor.Strategy.toPVM
#print XG.Binary.Factor.Strategy.probability
#print XG.Binary.Factor.Strategy.clause
#print XG.Binary.Factor.Strategy.win
#print XG.Binary.Factor.Perfect
#print XG.Cyclic.Factor.Measurement
#print XG.Cyclic.Factor.Strategy
#print XG.Cyclic.Factor.Strategy.probability
#print XG.Cyclic.Factor.Strategy.clause
#print XG.Cyclic.Factor.Perfect

#eval IO.println "\n=== 5. Distinguished sign membership ==="
#print XG.BWH.Letter
#print XG.BWH.tag
#print XG.BWH.Rel
#print XG.BWH.rels
#print XG.BWH.G
#print XG.BWH.gen
#print XG.BWH.x
#print XG.BWH.sigma
#print XG.BWH.bit
#print XG.BWH.block
#print XG.BWH.clause
#print XG.BWH.word
#print XG.BWH.H
#print XG.BWH.HE
#print XG.BWH.Refutes

#eval IO.println "\n=== 6. Encodings and programs ==="
#print XG.Wire.Raw
#print XG.Wire.pack
#print XG.Wire.OK
#print XG.Wire.encodeGame
#print XG.Wire.decideCode
#print XG.Wire.decideRaw
#print XG.decideXor
#print XG.Search.algorithm
#print XG.RatPoly.Parse.Game
#print XG.RatPoly.Parse.Game.wire
#print XG.RatPoly.Compile.canonical
#print XG.Stream.preface
#print XG.Stream.xorBits
#print XG.Stream.modBits
#print XG.Tape.Symbol
#print XG.Tape.input
#print XG.Tape.answer
#print XG.Tape.Decides
#print XG.Tape.TapeFunction
#print XG.Tape.StreamDecision

#eval IO.println "\n=== 7. Quantitative terms ==="
#print XG.RatPoly.degree
#print XG.RatPoly.colDepth
#print XG.RatPoly.bits
#print XG.RatPoly.budget
#print XG.Size.sizeBits
#print XG.Size.dim
#print XG.Cyclic.dim
#print XG.RatPoly.Compile.program
#print XG.RatPoly.Compile.A
#print XG.RatPoly.Compile.B
#print XG.RatPoly.Compile.execute
#print XG.RatPoly.Compile.bitCost
#print XG.RatPoly.Compile.Language

#eval IO.println "\n=== 8. Effective lifting ==="
#print XG.LiftRun.Solves
#print XG.LiftRun.Optimal
#print XG.LiftRun.Reports
#print XG.Marked.Solves
#print XG.Marked.Optimal
#print XG.Marked.Rep.solve
#print XG.Marked.Rep.code

#eval IO.println "\n=== 9. Observable equations ==="
#print XG.Ref.Obs
#print XG.Ref.Obs.joint
#print XG.Ref.Obs.sign
#print XG.Ref.Obs.clause
#print XG.Ref.Obs.score
#print XG.Ref.Obs.perfect
#print XG.Ref.scores
#print XG.Ref.perfect
#print XG.Ref.tensor

#eval IO.println "\n=== 10. Entry points ==="
#check @XG.main_results
#check @XG.lifting
#check @XG.Aug.torsionFree_dim
#check @XG.SimpOps.fill
#check @XG.Col.plan_exists
#check @XG.Col.op_raise
#check @XG.Grid.corrections
#check @XG.Grid.transfer_depth
#check @XG.Grid.primrec_bound
#check @XG.Pointed.lifting_at
#check @XG.Pointed.counts_iff
#check @XG.binary_results
#check @XG.BWH.criterion
#check @XG.BWH.gap_sharp
#check @XG.BWH.shortest
#check @XG.complete
#check @XG.RatPoly.Compile.fixed_program
#check @XG.MW.magnus_witt
#check @XG.MW.section10
#check @XG.MW.Bad.counterexample
#check @XG.Cayley.classification
#check @XG.Cayley.quantum
#check @XG.Cyclic.main
#check @XG.Cyclic.POVM.dilation
#check @XG.Cyclic.Algebraic.criterion
#check @XG.Cyclic.Code.extract_factors
#check @XG.Cyclic.Compile.fixed_program
#check @XG.Lat.projection_eq
#check @XG.Lat.exact_family
#check @XG.Lat.Query.characterization
#check @XG.Lat.Query.tape
#check @XG.Lat.member_iff
#check @XG.Lat.algorithms_agree
#check @XG.Tape.binary
#check @XG.Tape.Audit.binary_game
#check @XG.Tape.Audit.cyclic_game
#check @XG.Stream.binary_machine
#check @XG.Stream.cyclic_machine
#check @XG.FinalControl.dictionary
#check @XG.FinalControl.all_games
#check @XG.FinalControl.obstruction
#check @XG.Cyclic.Algebraic.sigma
#check @XG.Lat.Query.code
#check @XG.Lat.exact_representative
#check @XG.Lat.dual_certificate
#check @XG.LiftRun.lifting
#check @XG.LiftRun.effective
#check @XG.LiftRun.checked_not_necessary
#check @XG.FinDet.approximate
#check @XG.LiftRun.closed
#check @XG.LiftRun.no_lift
#check @XG.LiftRun.depth_two
#check @XG.LiftRun.Book.alternatives
#check @XG.LiftRun.Book.testP
#check @XG.LiftRun.unpromised
#check @XG.LiftRun.decode_domain
#check @XG.Marked.unpromised
#check @XG.Marked.code_domain
#check @XG.Marked.Rep.network
#check @XG.Marked.Rep.succeeds_code
#check @XG.Marked.Filter.find_eq
#check @XG.Marked.Example.attained
#check @XG.Marked.Example.loss
#check @XG.RatPoly.Compile.three_width
#check @XG.Ref.born
#check @XG.Ref.Obs.eq_one_iff
#check @XG.Ref.real_score
#check @XG.Ref.scores_eq
#check @XG.Ref.tensor_iff
#check @XG.Ref.threshold
#check @XG.Ref.decision
#check @XG.Ref.answer
