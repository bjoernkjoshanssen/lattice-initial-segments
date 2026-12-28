# Lattice initial segments of the Turing degrees

This repository proves Theorem 1.1 (restated as Theorem 4.1) of
Bjørn Kjos-Hanssen's *Lattice initial segments of the Turing degrees* in Lean 4.

**For every Turing degree x ≥ 0″ and every Σ⁰₂(x)-presentable bounded
upper semilattice L, there is a degree g < x with L ≅ [0, g].**

The main result is [`LIS.lattice_initial_segments`](LatticeInitialSegments/DegreeStatement.lean).
Here L is a type with `SemilatticeSup` and `BoundedOrder` instances.

```lean
theorem lattice_initial_segments {x : TotalDegree}
    (low : degreeJump (degreeJump (degree zero)) ≤ x)
    (S : SigmaTwoPresentable x L) :
    ∃ g : TotalDegree, g < x ∧ Nonempty (L ≃o Set.Iic g)
```

`TotalDegree` restricts Mathlib's ambient order to Turing degrees of total
oracles. Thus `Set.Iic g` is the entire initial segment [0, g].
The jump is the halting problem for the numbered oracle machines.
The presentation uses Definition 2.30. A surjection from names onto L
encodes the quotient, with mutual comparison exactly equality of values.

### Initial segments below the first jump

**Every Σ⁰₃-presentable bounded upper semilattice L is isomorphic to
[0, g] for some g < 0′.**

The full approximation construction proves the bound g ≤ 0′ directly in
[`LIS.sigma_three_initial_segment_le`](LatticeInitialSegments/FullInitialSegment.lean).
Applying it after adjoining a new greatest element gives
[`LIS.sigma_three_initial_segment`](LatticeInitialSegments/StrictInitialSegment.lean).
Both results include the one-element semilattice.

```lean
theorem sigma_three_initial_segment {L : Type} [SemilatticeSup L] [BoundedOrder L]
    (S : SigmaThreePresentable ⊥ L) :
    ∃ g : TotalDegree, g < Post.degreeJump ⊥ ∧ Nonempty (L ≃o Set.Iic g)
```

### Palomar submission

The [Challenge](SegmentsChallenge.lean) uses only Mathlib. The
[Solution](SegmentsSolution.lean) imports this project independently.
One [Comparator configuration](comparator.json) selects both results
and a supporting existence theorem.

| Declaration in `Segments` | Result in the proof library |
| --- | --- |
| `below_first_jump` | `LIS.sigma_three_initial_segment` |
| `below_prescribed_degree` | `LIS.lattice_initial_segments` |
| `jump_exists` | `LIS.Post.halt_ce` and `LIS.Post.CE.index` |

The Challenge quantifies over universal oracle halting sets. Membership
is coded by zero. Each such set is c.e. in its oracle and has every
relatively c.e. predicate as a column. Reading a fixed column reduces
any two choices to one another, so their degrees agree. The Solution
uses this observation to transport the presentation and the jump bounds
to the particular numbering used in the construction.

The first theorem gives the strict-bound corollary of
[Theorem 4.31](https://arxiv.org/abs/0901.3876v2) by a different
coordination of the priority requirements. The second follows the
author's prescribed-bound manuscript, whose numbering is used above.
[Formalization metadata](formalization.yaml) records the sources and
the role of AI in the proof and implementation.

To check both modules, run the following commands on a system with
Lean's Comparator sandbox available.

```sh
lake build SegmentsChallenge SegmentsSolution
lake comparator
```

Only the three statement placeholders in the Challenge use `sorry`.
The default build keeps the proof library independent of the Challenge.

### Jump and presentation results

* [RelativeJump.lean](LatticeInitialSegments/RelativeJump.lean) proves
  that every domain of an X-recursive partial function reduces to X′ by
  fixing a machine index. Both the jump and TOT use zero for yes.
* [RelativePost.lean](LatticeInitialSegments/RelativePost.lean) proves
  `LIS.Post.relative_post`, the equivalence of being c.e. in X′ and
  having an ∃∀ definition with an X-recursive matrix. For the forward
  implication the witness specifies an oracle use and a stage. A finite
  prefix of the approximation to X′ eventually stabilizes, so success
  at every later stage is equivalent to a genuine halting computation
  for some such witness.
* [TotalityDegree.lean](LatticeInitialSegments/TotalityDegree.lean)
  proves `LIS.Post.tot_degree`, deg(TOT) = 0″. The proof includes a
  primitive recursive many-one reduction of every Σ⁰₂ predicate to
  non-totality.
* [JumpGraph.lean](LatticeInitialSegments/JumpGraph.lean) recovers a
  total function from its c.e. graph by searching simultaneously over
  output values and simulation stages.
  [JumpPresentation.lean](LatticeInitialSegments/JumpPresentation.lean)
  proves `LIS.Guess.presentation_iff`. An X′-c.e. preorder and an
  X′-computable join give exactly the relative Σ⁰₂ normal form used
  in the construction. Both translations preserve the naming map and
  the join on names. `LIS.theorem11` gives the conclusion for a fixed X.
* [DegreeStatement.lean](LatticeInitialSegments/DegreeStatement.lean)
  proves jump monotonicity and independence from the representative
  of **x**, then derives the degree-level statement above.

### Presentations of intervals (Lemma 2.31)

[IntervalPresentation.lean](LatticeInitialSegments/IntervalPresentation.lean)
proves `LIS.interval_sigmaThree` for arbitrary total degrees a ≤ b, including
a = b. Here `SigmaThreePresentable b` abbreviates
`SigmaTwoPresentable (degreeJump b)`. For an initial segment use
`LIS.initial_segment_sigmaThree b`.

```lean
open LIS

example {a b : TotalDegree} [Fact (a ≤ b)] :
    SigmaThreePresentable b (Set.Icc a b) :=
  interval_sigmaThree Fact.out
```

Fix representatives A ≤ᵀ B and a B-index for A. The presentation allows
repeated names. [IntervalNames.lean](LatticeInitialSegments/IntervalNames.lean)
uses B″ to replace non-total indices by the fixed one, then pairs the
result with A. Every name now represents a degree in [a, b]. An index
for any degree already in the interval keeps its degree.
[DegreeJoin.lean](LatticeInitialSegments/DegreeJoin.lean) compiles
pointwise pairing on indices and proves it realizes the supremum.

[IntervalTest.lean](LatticeInitialSegments/IntervalTest.lean) verifies
a candidate reduction on total indices by a Π₂(B) test. For each input,
a witness specifies how much of the second output the reduction needs
and a common stage for the finite computations relative to B.
[IntervalQueries.lean](LatticeInitialSegments/IntervalQueries.lean)
decides this test and totality using B″. Searching for a reduction thus
makes the preorder c.e. in B″.

As an application, `LIS.presentation_of_cone_iso` combines Lemma 2.31
with Theorem 1.1. If x ≥ 0″ and [0, x] ≅ [0, y], every Σ⁰₂(x)-presentable
bounded upper semilattice has a Σ⁰₃(h) presentation for some h < y.
The proof restricts the isomorphism to a proper initial segment.

## What is proved

The declarations below are in the namespace `LIS.Table`.

* [Table.lean](LatticeInitialSegments/Table.lean) defines indexed equivalence
  relations satisfying the bottom, top and join equations. The separating
  seed on L collapses the principal filter of each label. Pullback along
  bounded join maps preserves the equations. Disjoint sums over a nontrivial
  lattice preserve them too. Separation is a separate property because a
  quotient map can identify labels.
* [Universal.lean](LatticeInitialSegments/Universal.lean) proves
  `finitePullbacks`. Given a finite table S over a finite nontrivial L
  and a fixed finite alphabet B, one finite extension U of S works
  simultaneously for **all** bounded join maps φ from L to any M and all
  M-tables T on B. Each admits an injection e into U with
  U(a, e(p), e(q)) ↔ T(φ(a), p, q). The proof enumerates the finitely many
  possible L-tables on B and takes successive disjoint sums.
* [Congruence.lean](LatticeInitialSegments/Congruence.lean) proves
  `agreement` (the greatest label of agreement used in Lemma 3.15) and
  `congruenceOrderIso`. For a finite bounded lattice L, a separating table
  with meet interpolation and global homogeneity gives an order isomorphism
  from the dual of L onto the congruences of the unary algebra of all table
  endomorphisms. The alphabet can be infinite. The proof first shows that
  the congruence generated by a pair is its agreement relation, then uses
  meet interpolation to combine these relations.
* [Glue.lean](LatticeInitialSegments/Glue.lean) combines two tables along
  designated pairs of points, identifying top-equivalent points by a quotient.
  The overlap and switching hypotheses ensure transitivity and the join law.
* [Interpolation.lean](LatticeInitialSegments/Interpolation.lean) proves the
  finite extension conclusions of Propositions 5.5 and 5.6 of Kjos-Hanssen
  and Shore, [*Lattice initial segments of the hyperdegrees*](https://arxiv.org/abs/1408.3147),
  specialized to a single lattice. Both follow from `bridge`. For meets,
  insert three one-point tables to get a path labelled x, y, x, y. For
  homogeneity, use three copies of the source table with both attachment
  labels equal to the top. The resulting maps f, g, h are embeddings and
  satisfy f(p) = i(u), f(q) = g(q), g(p) = h(p), h(q) = i(v), where i
  embeds the old table.
* [Stage.lean](LatticeInitialSegments/Stage.lean) proves `interpolation`
  for all requests from the old table simultaneously. Then `finiteStage`
  adds universality for a prescribed finite alphabet.

## Uniformly recursive tables

The declarations in this section are in `LIS.Code`. For any nontrivial finite
bounded lattice, `present` gives a numbering and a description d consisting of
the size, bottom and top labels, and the join and meet matrices. A stage
code pairs the alphabet size with the array of equivalence relations.

* [Codes.lean](LatticeInitialSegments/Codes.lean) and
  [Verifier.lean](LatticeInitialSegments/Verifier.lean) define the finite
  tests and prove `start_pr` and `step_pr` using Mathlib's `PrimrecPred`.
  A certificate includes a bound on the codes of the witness maps.
* [Search.lean](LatticeInitialSegments/Search.lean) proves
  `run_partrec : Partrec₂ run`. A single program searches for a separating
  seed, then iterates least-witness search. Stage n + 1 handles all the
  interpolation requests from stage n. It also embeds the table with code
  n if that code is valid, so every finite pullback gets a turn.
* [Presentation.lean](LatticeInitialSegments/Presentation.lean) and
  [Completeness.lean](LatticeInitialSegments/Completeness.lean) show that
  good certificates always exist. A permutation of the new alphabet keeps
  every old letter at its original index.
* [Sequence.lean](LatticeInitialSegments/Sequence.lean) proves `run_total`
  on valid lattice inputs, `Presentation.seq_computable` for the resulting
  sequence, and `Presentation.interpolates` for T3 and T4. The embedding
  between successive stages is literal inclusion of initial intervals.
* [Union.lean](LatticeInitialSegments/Union.lean) constructs a table on ℕ
  with T1 and T2. Every stage has at least two letters. The uniform program
  `query` reads agreement on any two letters by going to a large enough
  stage. See `query_partrec`, `Presentation.query_spec` and
  `Presentation.decidable_agreement`.
* [Switch.lean](LatticeInitialSegments/Switch.lean) proves the effective
  finite alternative T5′. For a bounded join map φ from L to M and a finite
  stage of M, `switch_computable` and `switch_spec` give a stage of L and an
  injection preserving and reflecting agreement after reindexing by φ.
  The uniform program `seek` takes a target description, source table code
  and label map code. Its correctness does not assume φ is injective.

These are computability proofs using Mathlib's partial recursive functions.
Invalid descriptions carry no termination guarantee. The searches are
intended for existence proofs and may be prohibitively slow to evaluate.

## Trees and projections

The main theorem of [Transfer.lean](LatticeInitialSegments/Transfer.lean)
is `LIS.Tree.projection_equiv` (Lemma 3.5). For every branch X of a φ-tree T
and every target label k, the k-projection of T[X] is Turing equivalent to
the φ(k)-projection of X. At the top label this gives `Tree.image_equiv`.
Both use Mathlib's `TuringEquivalent` on total numerical functions lifted
to partial functions.

* [Projection.lean](LatticeInitialSegments/Projection.lean) uses the least
  representative in the global table. It is no larger than the input letter,
  so it is also the least representative in any stage containing that letter.
  [Join.lean](LatticeInitialSegments/Join.lean) proves the join law of Lemma 3.2.
  Pointwise natural pairing realizes the degree join by `paired_lub`.
* [Trees.lean](LatticeInitialSegments/Trees.lean) enumerates each level of
  the legal source words and proves that the image of a branch has the
  prescribed initial segments. The tree is a total computable word map
  subject to the tree laws on legal words. Positive computable widths suffice
  for transfer. [Composition.lean](LatticeInitialSegments/Composition.lean)
  proves identity and composition, including Lemma 3.4(ii).
* To answer query n, both decoders enumerate level n+1. The forward
  decoder reads n+1 letters and the reverse decoder reads the height of
  that level. A matching row exists because the true branch supplies one.
  Agreement preservation and reflection make the answer independent of
  the chosen row. [Oracle.lean](LatticeInitialSegments/Oracle.lean) proves
  that computable prefix decoders give Turing reductions.
* [Functional.lean](LatticeInitialSegments/Functional.lean) verifies the
  finite-oracle convention of Section 3.2, including persistence on extension.
  [Uniform.lean](LatticeInitialSegments/Uniform.lean) and
  [Compiler.lean](LatticeInitialSegments/Compiler.lean) prove uniformity
  using `Nat.Partrec.Code`. The general compiler takes indices for the source
  levels, tree and two word projections. For fixed spaces, label map and
  finite numbering, `Tree.uniform_indices` needs only the tree index and
  the label. Its output indices act on pairs of a query and a finite word.

## Restriction, changing lattices, and diagonalization

* [Restriction.lean](LatticeInitialSegments/Restriction.lean) and
  [Delay.lean](LatticeInitialSegments/Delay.lean) prove Lemma 3.4(i).
  `Schedule.after` combines a shift of coordinates with a delay in the
  alphabet stages. `Refines.trans` concatenates stems and adds delays,
  and `Refines.subset` proves inclusion of the resulting branch sets.
* [Coordinate.lean](LatticeInitialSegments/Coordinate.lean) proves the
  coordinate-dependent version of Lemma 3.4(iii).
  [PacedSwitch.lean](LatticeInitialSegments/PacedSwitch.lean) implements
  the tree part of the switch in Section 4.1. After an initial wait, the
  source schedule advances by one whenever the next finite embedding fits
  in the available target stage. This differs from the maximum in the paper.
  The new schedule is computable, nondecreasing and unbounded even when
  the stage requirements of successive embeddings fluctuate.
  `Code.switchTree` includes the initial zero stem, and `Code.switch_extends`
  checks preservation of the old root. The embeddings need no coherence
  across different positions.
* [Diagonal.lean](LatticeInitialSegments/Diagonal.lean) defines finite
  oracle functionals and proves the existence part of Lemma 3.6.
  Since each stage separates, a pair of letters at position zero suffices.
  A certificate gives a legal stem and a coordinate where no finite
  extension can yield the correct answer. `Tree.defeats` rules out the
  specified computation on every branch above the stem.
* [JumpSearch.lean](LatticeInitialSegments/JumpSearch.lean) proves a general
  uniform search principle for Π⁰₁ conditions with the universal halting set
  as oracle. [DiagonalSearch.lean](LatticeInitialSegments/DiagonalSearch.lean)
  applies it in `LIS.Diagonal.lemma36`. One search works on descriptions
  containing program indices for source levels, the tree, both target
  projections and the functional. `Diagonal.descriptions` supplies such
  indices. Correctness and termination are asserted for valid inputs.

### Hereditary totality and stabilization

* [Stability.lean](LatticeInitialSegments/Stability.lean) codes a delayed
  restriction by a stem and a delay. `Code.Presentation.hereditary_iff`
  identifies the search condition with Definition 3.7. If it fails,
  `lemma38` and `divergence_on_branches` give a single input on which
  every branch of the selected restriction diverges. Hereditary totality
  passes to refinements.
* In the same file, equality of projections includes equality of lengths
  by `Table.project_eq`. The nonsplitting set K contains top, is upward
  closed and grows under restriction. `lemma310` maximizes its cardinality
  and `stable_child` proves that stability persists.
* [TotalitySearch.lean](LatticeInitialSegments/TotalitySearch.lean) proves
  uniform search for Π⁰₂ certificates relative to `LIS.tot`, the characteristic
  function of program totality with zero for yes. We use TOT as the standard
  representative of **0**″. The equivalence with the iterated halting problem
  is not proved here.
* [RestrictionTests.lean](LatticeInitialSegments/RestrictionTests.lean) and
  [StabilitySearch.lean](LatticeInitialSegments/StabilitySearch.lean) give
  uniform procedures from the pair of indices for the tree and functional,
  for a fixed presentation and schedule. `RestrictionTask.totalitySearch` decides
  hereditary totality and returns a divergent restriction and input on failure.
  Given failure, `RestrictionTask.divergenceSearch` needs only the halting oracle.
  `RestrictionTask.stabilitySearch` returns a legal stable restriction and a list
  representing its exact K. Each listed label must have no splitting, and
  each omitted label must admit a splitting on every further restriction.
  This gives one Π⁰₂ search. A finite label coding is supplied by
  `labelCoding`. `RestrictionTask.restrictionIndex` compiles the resulting node
  program by primitive recursion.

### String interpolation and finite splitting levels

* [StringInterpolation.lean](LatticeInitialSegments/StringInterpolation.lean)
  lifts the fixed patterns of T3 and T4 to strings with coordinate-dependent
  alphabet bounds (Lemma 3.11). `Code.Presentation.stringMeet` uses four
  edges in the order k, l, k, l. `stringHom` gives three alternating maps.
  All coordinates use the same pattern, so no synchronization argument is
  needed. A constant fourth map at the endpoint is used in the splitting proof.
* [CommonSuffix.lean](LatticeInitialSegments/CommonSuffix.lean) uses ordinary
  tree totality to obtain a common convergence suffix for a finite family on
  one level. [LeastLabel.lean](LatticeInitialSegments/LeastLabel.lean)
  applies this to the meet interpolants on a restriction with one extra unit
  of delay. `Code.Presentation.K_meet` proves meet closure, and `lemma312`
  proves K is principal on any total stable restriction.
* [Prolongation.lean](LatticeInitialSegments/Prolongation.lean) uses
  homogeneity to move a split above one stem to a split between extensions
  of two prescribed stems of equal length. The extension acts on the whole
  alphabet and preserves all congruences.
* [SplittingLevel.lean](LatticeInitialSegments/SplittingLevel.lean) proves
  the finite existence step of Lemma 3.15. `Code.Presentation.splittingLevel`
  gives a common positive block length and one block for each letter.
  The blocks preserve and reflect every congruence, work above every legal
  parent on the given level, and force convergence below any given finite
  bound. Letters inequivalent modulo the least label force a split even
  across distinct parents. This stronger finite requirement lets the proof
  handle all parent pairs directly.

### Recursive splitting trees and the computation lemma

* [BoundedChecks.lean](LatticeInitialSegments/BoundedChecks.lean) and
  [RowSearch.lean](LatticeInitialSegments/RowSearch.lean) implement the
  finite tests and uniform search. A candidate consists of a positive
  block length and a list of blocks. The search terminates by
  `Code.Presentation.splittingLevel`. For a conflict it suffices to test
  inputs below the length of the first output node.
* [BlockRecursion.lean](LatticeInitialSegments/BlockRecursion.lean) builds
  the heights, new schedule and node function by recursion.
  [SplittingTree.lean](LatticeInitialSegments/SplittingTree.lean) proves
  the tree laws and all three splitting conditions of Definition 3.13.
  `Plan.lemma315` applies on a total stable restriction whose initial
  alphabet stage is positive. `Plan.programs` compiles indices for the
  schedule, splitting tree and composite without an oracle.
* [Computation.lean](LatticeInitialSegments/Computation.lean) proves
  `Tree.Splitting.lemma314` for any composite satisfying the three conditions.
  For every path G, the functional computes a total Y of the same Turing
  degree as the k-projection of G. To read Y(n), the forward decoder uses
  n + 1 projected letters. The reverse decoder uses the composite height
  at level n + 1 and checks only the defined finite answers. Both decoders
  work on every path of the given tree.
* [Alternatives.lean](LatticeInitialSegments/Alternatives.lean) and
  [Reduction.lean](LatticeInitialSegments/Reduction.lean) prove
  `LIS.proposition316` and `RestrictionTask.uniform316`. A single search
  relative to TOT returns a case flag, a stem and delay, and the indices
  of the restricted tree and its schedule. In the divergence case one
  input witnesses failure on every branch. In the total case the output
  includes the least label and indices for the new schedule, splitting
  tree and composite. The search verifies the proposed principal filter
  directly. Uniformity here is in the tree and functional indices for a
  fixed presentation and input schedule.

### Guessable direct limits and finite injury

The declarations in this section use the namespace `LIS.Guess`.

* [GuessModels.lean](LatticeInitialSegments/GuessModels.lean) and
  [GuessLattice.lean](LatticeInitialSegments/GuessLattice.lean) construct
  one binary tree of finite nontrivial lattices. A model lists the generators
  sent to zero by a bounded join map into the two-element lattice. A finite
  join is represented by the set of models sending it to one. At a positive
  guess, keep only models satisfying the new equation, unless that would
  empty the list. Each child therefore restricts to allowed parent models,
  and copying a word induces a bounded join map. This implements the
  consistency check inside the diagram.
* [GuessLimit.lean](LatticeInitialSegments/GuessLimit.lean) defines the
  direct-limit order by comparison at a common later stage and quotients by
  mutual comparison. `Names.threshold` supplies separating models from the
  principal ideals of the target. `Names.reduce_word` reduces each finite
  join to a single generator at all sufficiently late true stages.
  `Names.iso` identifies the ordered quotient with the target.
* [GuessCertificate.lean](LatticeInitialSegments/GuessCertificate.lean),
  [GuessVerifier.lean](LatticeInitialSegments/GuessVerifier.lean) and
  [Guessable.lean](LatticeInitialSegments/Guessable.lean) prove that the
  lattice tables and transition codes are computable on every finite guess.
  The numbering uses the same `Code.Presentation` and `Code.mapCode` as
  the switching construction.
* [GuessNormal.lean](LatticeInitialSegments/GuessNormal.lean) starts at
  the two Σ⁰₂(X) formulas in the proof of Proposition 2.34. `SigmaTwo`
  gives a surjective naming, a join on names, and X-recursive matrices
  for the order and the graph of that join. `normal` handles repeated names
  and renumbers the bounds. [DirectLimit.lean](LatticeInitialSegments/DirectLimit.lean)
  combines these results in `proposition234`. The jump-based inputs
  for these normal forms are supplied by `JumpPresentation.normal`.
* [FiniteInjury.lean](LatticeInitialSegments/FiniteInjury.lean) proves
  Lemma 4.3 for every run obeying the three transition rules. A switch
  stores a bit and arbitrary data. After the final switch at level n the
  whole stack through that level is permanent, the next transition performs
  Req(n), and no later transition performs it. [GuessRun.lean](LatticeInitialSegments/GuessRun.lean)
  implements the bounded scan for the first failed guess and the phase
  changes. `final_requirement` applies the theorem to this scheduler.

### Trees along the true path and Lemma 4.4

* [Conditions.lean](LatticeInitialSegments/Conditions.lean) stores the
  composite tree down to level zero. `E.Refines F` means that F factors
  through E via a tree for the transition between their labels. On injury,
  the saved tree has a unique legal input mapping to the current root.
  Restricting there before switching to the corrected guess preserves
  the entire committed word.
* [TreeRun.lean](LatticeInitialSegments/TreeRun.lean) constructs runs with
  saved trees for any admissible requirement. [Settled.lean](LatticeInitialSegments/Settled.lean)
  proves Lemma 4.2 and unbounded root length. At positive depth we take
  the composite immediately **after** the final requirement at that depth.
  All subsequent conditions factor through it.
* [Fusion.lean](LatticeInitialSegments/Fusion.lean) proves branch closure
  from arbitrarily long image nodes by taking their ancestors. The root
  union g has a unique preimage G at every stabilized level. `Trace.factor_G`
  gives (4.1) for any two ordered levels with this choice of composites.
* [DegreeMap.lean](LatticeInitialSegments/DegreeMap.lean) proves Lemma
  4.4(i)–(ii). The projected degrees commute with every transition, send
  top to the degree of g and bottom to the degree of the zero function,
  and induce a monotone map on the quotient. `TotalDegree` restricts
  Mathlib's degree order to degrees represented by total functions.
* [Capture.lean](LatticeInitialSegments/Capture.lean) uses Proposition 3.16
  for (S) and a proper extension for (E). [Avoidance.lean](LatticeInitialSegments/Avoidance.lean)
  includes (N) for any fixed noncomputable K. In `avoidance_run` every
  finite-oracle functional fails to compute K from g, and every total
  output on g has degree in the range. The construction uses the
  effective numbering below. `range_below` proves K ≰ᵀ g and identifies
  the range with the entire lower cone of g among total degrees.

### Numbered functionals, Lemma 4.4(iv) and effective avoidance

* [Approximation.lean](LatticeInitialSegments/Approximation.lean) and
  [Simulation.lean](LatticeInitialSegments/Simulation.lean) simulate each
  rule of Mathlib's `Nat.RecursiveIn` on finite prefixes. Every answer
  is sound, and each actual answer appears on all sufficiently long
  prefixes. For minimization this includes the finitely many preceding
  negative tests.
* [Numbering.lean](LatticeInitialSegments/Numbering.lean) gives a primitive
  recursive evaluator in the index, query and finite word. Stage s uses
  the left unpairing coordinate of s as prefix length and s as fuel.
  Keeping the first successful answer enforces persistence for every
  index. [Representation.lean](LatticeInitialSegments/Representation.lean)
  proves completeness for total Turing reductions. The reverse direction
  in [ReadLimit.lean](LatticeInitialSegments/ReadLimit.lean) gives
  `numbered_iff`. Thus `Trace.lower_cone` applies directly to Mathlib
  reductions.
* [HaltingApprox.lean](LatticeInitialSegments/HaltingApprox.lean) proves
  noncomputability and pointwise stabilization of the bounded simulation
  of the halting set K. [AvoidanceSearch.lean](LatticeInitialSegments/AvoidanceSearch.lean)
  uses one TOT search for (N). A candidate must have a legal stem.
  For every competing candidate and every starting stage, at some later
  stage a disagreement by the competitor must imply one by the chosen
  candidate. Stabilization makes this equivalent to finding a genuine
  disagreement if any exists. Otherwise every legal stem qualifies.
* [AvoidanceCompiler.lean](LatticeInitialSegments/AvoidanceCompiler.lean)
  returns the stem and ordinary indices for the restricted tree, width
  function and schedule, uniformly across conditions with valid input
  indices. [NumberedRun.lean](LatticeInitialSegments/NumberedRun.lean)
  uses the same oracle program at every (N) step. `Trace.read_limit`
  waits for a root long enough to read the requested digit. No modulus
  of stabilization is required.

### Diagonalization across levels and order reflection

* [Records.lean](LatticeInitialSegments/Records.lean) proves that the
  stack seen at the last execution of requirement n contains the exact
  final composite for every depth i ≤ n. Injury at i corrects the switch
  bit while keeping that composite.
* [DiagonalFactor.lean](LatticeInitialSegments/DiagonalFactor.lean)
  applies the generalized Lemma 3.6 directly to the tree Q factoring
  the current composite through the saved one. The separation test
  uses the images of a and b in the current lattice. The functional
  acts on the b-projection of Q's output and attempts to compute its
  a-projection, both in the saved lattice. This avoids composing the
  functional with two auxiliary reductions.
* [LabelCompiler.lean](LatticeInitialSegments/LabelCompiler.lean)
  compiles a projection from a guess and a word naming a label.
  [FactorCompiler.lean](LatticeInitialSegments/FactorCompiler.lean)
  recovers Q on legal words by searching for the unique preimage of
  the current node under the saved tree. `Condition.uniformD` combines
  these compilers with the functional numbering, providing the five
  indices for the halting-oracle search by a primitive recursive map.
* [Requests.lean](LatticeInitialSegments/Requests.lean) schedules
  every tuple of earlier level, functional and two words. We perform
  (D) before (N). All subsequent restrictions preserve the failure
  of the proposed reduction. [Reflection.lean](LatticeInitialSegments/Reflection.lean)
  proves Lemma 4.4(iii) by first moving both labels to a common level.
  `Trace.segment` combines order reflection and surjectivity.
* [InitialSegment.lean](LatticeInitialSegments/InitialSegment.lean)
  gives a simultaneous run for all four requirements and an unconditional
  realization for arbitrary countable bounded upper semilattices. The
  one-element case uses the computable degree. For a nontrivial order,
  an arbitrary enumeration suffices when no bound is prescribed.
* [StageIteration.lean](LatticeInitialSegments/StageIteration.lean)
  proves that a single X-recursive step on valid state descriptions
  gives an X-recursive sequence of encoded roots. `initial_segment_of_stages`
  derives the strictly bounded conclusion from `SigmaTwo X L`,
  TOT ≤ᵀ X and the explicit `EffectiveStages X` hypothesis.

### Computing the refinements

* [ProgramSearch.lean](LatticeInitialSegments/ProgramSearch.lean) searches
  with TOT for an ordinary total program and finite auxiliary data passing
  a family of ∀∃ tests. Totality is checked separately so that a partial
  candidate cannot evade a test.
* [SplitCertificate.lean](LatticeInitialSegments/SplitCertificate.lean)
  specifies a schedule and factor tree by tests on finite words. Each
  candidate must preserve agreement at every label. It must also give
  either one fixed input of divergence throughout the tree or a label
  whose agreement relation coincides with absence of splitting at equal
  lengths, with convergence up to the level.
  [SplitExistence.lean](LatticeInitialSegments/SplitExistence.lean)
  supplies a candidate using the fixed-lattice construction.
  [SplitLaws.lean](LatticeInitialSegments/SplitLaws.lean) proves soundness.
  [SplitCompiler.lean](LatticeInitialSegments/SplitCompiler.lean)
  proves `Split.uniformSE` across varying guesses and schedules.
* [RequirementAction.lean](LatticeInitialSegments/RequirementAction.lean)
  proves `Execute.requirements`. Given the current condition and the
  requested saved condition, it returns ordinary program indices for the
  widths, nodes and schedule of the refinement. The diagonal search is
  run only when applicable.
* [SwitchCompiler.lean](LatticeInitialSegments/SwitchCompiler.lean)
  compiles the switch for either guess bit.
  [RepairAction.lean](LatticeInitialSegments/RepairAction.lean)
  finds the preimage of the current root in the saved tree, restricts
  there and compiles the corrected switch.

### Implementing a stage

* [StageControl.lean](LatticeInitialSegments/StageControl.lean) bounds the
  test queries for all prefixes at a given stage. Using the answers from X,
  it computes the index of the first failed positive guess, or the stack
  length if none failed, and the prospective switch bit.
* [StageStack.lean](LatticeInitialSegments/StageStack.lean) relates the
  stack of ordinary program indices to the saved conditions. It proves
  cleanliness before the first failure.
* [StageBranches.lean](LatticeInitialSegments/StageBranches.lean) verifies
  all three branches against `Step`. A repair preserves the saved composite
  at the corrected depth. In the requirement phase the requested depth is
  always available.
* [EffectiveStages.lean](LatticeInitialSegments/EffectiveStages.lean)
  dispatches to the selected branch and computes the root of the resulting
  tree. This proves `effectiveStages` from TOT ≤ᵀ X and discharges the last
  construction hypothesis of `initial_segment_of_stages`.

## Full approximation below 0′

For nontrivial L, a single computable run produces a limit G ≤ᵀ 0′.
The projection degrees preserve joins and both bounds. Splitting (**S**)
gives range [0, deg(G)], and diagonalization (**D**) makes the map reflect
order. Together these give the isomorphism. For trivial L take g = 0.
The final step below obtains strictness by changing the input semilattice.

### Local computation

* [LocalRecords.lean](LatticeInitialSegments/LocalRecords.lean) defines a
  splitting record over one stem. A branch can have arbitrarily long covered
  prefixes even if there is no splitting promise in other cones. The separate
  no-conflict assumption applies everywhere in the formal product.
* [LocalComputation.lean](LatticeInitialSegments/LocalComputation.lean)
  proves `LIS.Tree.local_computation`. If Ψ computes Y on the image of the
  covered branch Z, then Y ≡ᵀ πₖZ. Both reductions use unbounded searches.
  There is no uniform convergence requirement on other branches.

For the reverse reduction, search for one finite word x long enough to
certify the requested projection prefix. At each j up to the requested
coordinate, check every word on the same level that literally agrees with
x below j and whose defined answers match Y. All such alternatives must agree
with x modulo k through j. Local splitting records guarantee that sufficiently
long true prefixes pass. To prove soundness for an arbitrary passing x,
splice its first j letters onto the true tail. By induction that word has
the correct projection, so no-conflict makes it a matching alternative.
The decoder never needs to recognize a true record or enumerate the records.

### Nested interruptions and the limit

* [Suspension.lean](LatticeInitialSegments/Suspension.lean) models nested
  requests for new rows. A negative answer suspends all unfinished writers.
  Older layers may grow, and new layers receive fresh identifiers. Publication
  uses the saved base without testing for staleness. Theorems
  `LIS.Full.State.Reachable.resume` and `prefix` prove that restoration
  preserves the bases and that all published rows persist. Two example runs
  exercise nested interruptions.
* [Revision.lean](LatticeInitialSegments/Revision.lean) proves stabilization
  of every finite instruction prefix under oldest-first revision, assuming
  persistent evidence and permanent corrections. The scan is primitive
  recursive for primitive recursive tests and corrections. For computable
  stage outputs extending the retained commitments, unbounded progress on
  the permanent history gives a limit computable in 0′.
* [Checkpoints.lean](LatticeInitialSegments/Checkpoints.lean) proves that
  the first refutation selects the corresponding safe restoration in the
  stack of suspended writers, assuming the history and stack correspond.
* [PublishedTree.lean](LatticeInitialSegments/PublishedTree.lean) connects
  the log to the decoder. `LIS.Full.Publication.capture` recovers a computable
  tree and identifies a total output with a parent projection, given a
  computable publication run, the finite tree laws, sufficient records along
  the branch and no conflict modulo k above the installation stem.

### Asking the parent for room

The two negative replies correspond to Objectives 2 and 3 in
[Remark 4.18](https://arxiv.org/pdf/0901.3876#page=31). One forces
divergence, and the other restarts with no splitting modulo a strictly
smaller label. In either case the request to the parent starts at the
image of the **committed** word. It never needs to commit to a tentative
leaf to ask a question about that leaf.

* [LocalQueries.lean](LatticeInitialSegments/LocalQueries.lean) and
  [LocalPair.lean](LatticeInitialSegments/LocalPair.lean) prove
  `LIS.Full.pair_protocol`. One splitting question gives both endpoint
  values. The meet and homogeneity chains each need at most three more
  convergence questions. A difference on a k-edge refutes the current
  promise and makes the procedure wait for revision.
* [LocalLevel.lean](LatticeInitialSegments/LocalLevel.lean) and
  [GrowRows.lean](LatticeInitialSegments/GrowRows.lean) refine a whole level
  of N words in at most 7N² questions. A block may read an old coordinate.
  All earlier rows, all lattice projections and earlier splits are preserved.
* [CoverRequest.lean](LatticeInitialSegments/CoverRequest.lean) proves
  `LIS.Full.cover_step` under the current no-conflict promise. If the old
  height is n and the requested depth is d, the record is made at
  H = max(n + 1, d). A successful parent call covers the images of every
  eligible extension through depth d. The caller chooses its extension
  afterwards. `Room.fixed` handles an intervening fixed map.
* [ParentEvidence.lean](LatticeInitialSegments/ParentEvidence.lean) and
  [Restart.lean](LatticeInitialSegments/Restart.lean) interpret answers on
  partial logs, prove the two outcomes on a surviving parent, and connect
  repeated coverage to the decoder via `Publication.capture_of_covered`.
* [QueryTests.lean](LatticeInitialSegments/QueryTests.lean) and
  [QueryMonitor.lean](LatticeInitialSegments/QueryMonitor.lean) check
  finite witnesses uniformly in the functional index. The bounded scan
  tests candidate snapshots against the current rows. Once a witness is
  found it supplies a permanent correction, even if its two computations
  came from different stages.
* [LocalResolution.lean](LatticeInitialSegments/LocalResolution.lean)
  proves that a batch or a reason for waiting is supported by finite
  evidence. `wait_refutes` gives a correction to the earlier question that
  installed the smaller label. `Batch.publish` connects a successful batch
  to the suspension machine.

### Computing and resuming one request

For a fixed finite lattice presentation, the controller takes the saved
rows, committed word, requested depth, label and list of positive replies.
It can return a tentative batch, ask a question, or wait for revision.
The bound of 7N² counts logical questions. There is no bound on the real
stage at which a witness will appear.

* [Dialogue.lean](LatticeInitialSegments/Dialogue.lean) defines `Drives`,
  which verifies a particular function on every admissible reply history.
  [FindMeet.lean](LatticeInitialSegments/FindMeet.lean) and
  [FindHom.lean](LatticeInitialSegments/FindHom.lean) search computably
  for the agreement label, meet interpolants and homogeneity maps. The
  searches terminate even on malformed input.
* [PairCorrect.lean](LatticeInitialSegments/PairCorrect.lean) proves
  `pair_controller`. A successful pair consumes exactly seven replies.
  [RowCorrect.lean](LatticeInitialSegments/RowCorrect.lean) verifies that
  each update preserves all earlier splits.
  [ExtensionProgram.lean](LatticeInitialSegments/ExtensionProgram.lean)
  proves `LIS.Full.Dialogue.extension_controller` for a whole request.
* [ReplayLimit.lean](LatticeInitialSegments/ReplayLimit.lean) proves
  `LIS.Full.Dialogue.local_approximation`. The stage program sees just the
  current parent rows, clock, functional index and fixed base in addition
  to the request. Every return or wait already has finite evidence.
  On any increasing log, even one that stops growing, the command settles.
  A question left unanswered in the limit justifies its specific restart
  or divergence.
* [CallMonitor.lean](LatticeInitialSegments/CallMonitor.lean) and
  [ResumeCall.lean](LatticeInitialSegments/ResumeCall.lean) connect the
  controller to oldest-first revision. A fresh scan may find a smaller
  witness code later. `Cursor.permanent` shows that after a sound prefix,
  a recorded checkpoint either survives with a justified command or is
  replaced by a permanent correction. Its actual witness advances the
  saved computation by one reply.

### The call stack and the publication log

Each growing tree has a writer number i. At real stage t the finite tree
visible under that number is `P.rows i t`. A row gives the images of all
legal inputs at one level. To **publish** is to append a batch of completed
rows. For example, a writer with levels 0 through 3 can prepare levels 4
and 5 while asking its parent for room. If the parent interrupts, the
private batch can disappear. If the writer publishes first, levels 4 and 5
remain available even if the attempt is later abandoned. In Lean the
structure [Publication](LatticeInitialSegments/PublishedTree.lean)
records the entire run, including all writers and stages.

A revision rewinds the history and restores the caller's unfinished
writers. **Published rows persist.** A saved question refers to its parent
by a list of fixed programs and growing identifiers. Looking up those
identifiers gives the parent as it is now, including any rows published
while the caller was suspended.

* [RowComposition.lean](LatticeInitialSegments/RowComposition.lean) and
  [CompositeLaws.lean](LatticeInitialSegments/CompositeLaws.lean) compose
  finite tables and preserve the tree laws across changes of lattice.
  All legal inputs at a given level have images of the same length. One
  height test therefore suffices to check whether the older table can
  handle the whole level. Extending either table preserves every old row
  of the composite literally.
* [FixedRows.lean](LatticeInitialSegments/FixedRows.lean) compiles a
  fixed tree from indices for its levels and node map. Bounded simulation
  exposes the longest completed initial segment at each clock value.
  [ParentStack.lean](LatticeInitialSegments/ParentStack.lean) proves that
  reading a composite is computable uniformly in the stack description.
  [CompositeLog.lean](LatticeInitialSegments/CompositeLog.lean) recovers
  a recursive tree from the finite laws and unbounded image lengths.
* [MachineStep.lean](LatticeInitialSegments/MachineStep.lean) and
  [MachineRun.lean](LatticeInitialSegments/MachineRun.lean) construct
  the publications and the history together from one computable policy.
  The unanswered questions determine the stack of suspended writers.
  The oldest refutation takes precedence over the proposed instruction.
  [ResumeStage.lean](LatticeInitialSegments/ResumeStage.lean) locates a
  real stage at which a permanent positive reply returns control to the
  caller with its original writer bases.
* [ExtensionPolicy.lean](LatticeInitialSegments/ExtensionPolicy.lean)
  proves `LIS.Full.Machine.extension_policy`. For a fixed presentation,
  one computable handler resumes every request, with the caller, route,
  source and request encoded in the return address. Starting from a sound
  history, the permanent history grows by one instruction per positive
  reply (at most 7N²) and one for the exit. The surrounding policy chooses
  what to do after a negative answer. The possible exits include waiting
  for revision when the current promise has been refuted.

[FeedbackConvergence.lean](LatticeInitialSegments/FeedbackConvergence.lean)
proves `LIS.Full.Machine.Feedback.example_run` for every finite presentation.
Starting with empty memory, a child asks a convergence question before
the parent's first row is available. Its provisional negative answer lets
the parent publish that row. A computation on the row overturns the answer.
The instructions that produced the row disappear from the history, the
row survives, and the restored child publishes its own root.

### Changing finite lattices on the machine

[LIS.Full.Diagram.Pilot.projections](LatticeInitialSegments/DiagramDegrees.lean)
runs the entire diagram for any nontrivial Σ⁰₃-presentable bounded upper
semilattice L. The policy starts with an empty history. After each new or
replacement switch it waits for the image of the one-letter word [0] and
commits the new suffix. This is a test of the scheduler with a simple
growth instruction in place of the degree requirements.

* [JumpReturn.lean](LatticeInitialSegments/JumpReturn.lean) runs a partial
  0′-recursive action on its promised inputs. A finite trial specifies a
  use and a stage of the jump approximation. The monitor rejects a missing
  answer or a later change below the use. This lets
  [DiagramScan.lean](LatticeInitialSegments/DiagramScan.lean) reuse the
  bounded scan from forcing at every node.
* [StandardSwitch.lean](LatticeInitialSegments/StandardSwitch.lean) and
  [SwitchProgram.lean](LatticeInitialSegments/SwitchProgram.lean) keep
  the standard product at every node. If an embedding of the next letter
  needs a later table in the older product, zeros are inserted immediately
  before that letter. The empty word maps to the prescribed stem. The
  projection equivalence uses the actual transition map, even when two
  labels acquire the same image.
* An erroneous jump trial causes revision. A genuine failure of a positive
  diagram guess changes the switch at the **current** physical stem.
  [DiagramCall.lean](LatticeInitialSegments/DiagramCall.lean) proves that
  the machine retires younger writers, finds the current preimage in the
  saved route and continues at the correct logical round. The preimage
  search only needs a published image of that stem.
* [DiagramFactors.lean](LatticeInitialSegments/DiagramFactors.lean) proves
  that this last condition persists when a legal image is committed in
  the youngest route. It suffices to factor adjacent routes through
  partial logs satisfying the finite tree laws. This invariant survives
  installing a growing frame, truncating the stack and changing lattices.
* [DiagramTraversal.lean](LatticeInitialSegments/DiagramTraversal.lean)
  verifies the infinite test. The logical rounds occur at strictly
  increasing sound stages of one computable run. Lemma 4.3 gives
  unbounded growth and stabilization of each saved route along the true
  path. The policy never has to recognize these stages.

### Recursive requests across changing lattices

[LIS.Full.Splitting.Cover.Position.cover](LatticeInitialSegments/RoomReturn.lean)
verifies one request on the real machine. Start at a sound history with
a covered input x, its physical image as the current commitment and the
corresponding active writers. The chain can mix diagram switches, fixed
cones and growing writers. At a strictly later sound stage one of two
things has happened.

* On success the physical stem is unchanged. **Every** legal extension
  of x through the requested depth has published images and coverage
  throughout the chain. The caller can now choose one.
  [Position.choose](LatticeInitialSegments/RoomCommit.lean) proves that
  a strict extension gives strict physical growth.
* On interruption the machine has discarded all pending work and
  committed the selected word through the remaining older frames. The
  new physical stem extends the old one, possibly with equality. There
  are strictly fewer active writers at this point. The reply contains
  the saved ticket and either the smaller label or the divergence input.

The proof uses the following parts of the machine.

* [StageLabels.lean](LatticeInitialSegments/StageLabels.lean),
  [StageHomogeneity.lean](LatticeInitialSegments/StageHomogeneity.lean)
  and [StageMonitors.lean](LatticeInitialSegments/StageMonitors.lean)
  compute the local choices and test programs uniformly in the diagram
  node. [NumberedPlays.lean](LatticeInitialSegments/NumberedPlays.lean)
  proves that using numerical labels preserves the dialogue. On
  correction [Engine.finish](LatticeInitialSegments/SplittingReturn.lean)
  uses the original node and the original writer bases.
* [RoomProgram.lean](LatticeInitialSegments/RoomProgram.lean) and
  [RoomStack.lean](LatticeInitialSegments/RoomStack.lean) implement and
  verify both passes through the stack. Each growing frame reads its
  actual rows on entry. Both kinds of recursive call start from the
  image of the current commitment. A batch stays private until the
  older frames grant room. Publication then runs oldest first. An
  older interruption supersedes a younger one, even during the call
  to secure the younger interruption.
* [RoomRestart.lean](LatticeInitialSegments/RoomRestart.lean) supplies
  one computable controller for calls and writer allocation. The
  invariant `Wired` says each writer saved the route through the older
  frames. Given this invariant, `Stopped.restart` uses the smaller
  label from the reply and the accumulated base. `Stopped.divergence`
  retains the exact input on which convergence failed.
* [RoomReady.lean](LatticeInitialSegments/RoomReady.lean) states the
  hypotheses explicitly. Coverage is needed at the current word.
  No conflict modulo the label is required above the writer's **root**,
  since the decoder can consult records outside the current cone.
* [TreeOwners.lean](LatticeInitialSegments/TreeOwners.lean) records the
  lattice node at allocation, even if a later revision removes the
  allocation from the visible history.
  [TreeTest.lean](LatticeInitialSegments/TreeTest.lean) checks legality,
  preservation and reflection of the prefix order, uniform image length
  on each level and transfer of all lattice congruences.
  [SafePolicy.lean](LatticeInitialSegments/SafePolicy.lean) runs this
  computable test on the old rows together with the proposed batch.
  [Checked.all](LatticeInitialSegments/PublicationSafety.lean) proves
  the four laws at every real stage, including speculative writes.
  [At.publish](LatticeInitialSegments/RoomStages.lean) proves the test
  accepts the batches produced on a sound call.

### From permanent commitments to degrees

[MachineLimit.lean](LatticeInitialSegments/MachineLimit.lean) proves that
unbounded permanent stems give a limit G ≤ᵀ 0′.
[StackCapture.lean](LatticeInitialSegments/StackCapture.lean) proves
`LIS.Full.Machine.Secured.capture`. Suppose arbitrarily long permanent
stems are images of covered inputs at a surviving writer. Given the finite
tree laws and no conflict modulo k above its root, the proof recovers the
source branch and identifies the degree of a total output on G with the
corresponding projection. Totality of the parent tree follows in the proof.

[DiagramFusion.lean](LatticeInitialSegments/DiagramFusion.lean) recovers
compatible source paths from the surviving routes. Given unbounded growth,
the intermediate factors on the true path are total, even if they were
initially partial. The projection degrees therefore agree under all the
transition maps and give a well-defined map from L to [0, deg(G)].

[DiagramSegment.lean](LatticeInitialSegments/DiagramSegment.lean) connects
a covered splitting attempt to this map. Its theorem
`LIS.Full.Diagram.Paths.initialSegment` gives the desired isomorphism and
strict bound **conditional on** three requirements.

* **D**. Every reduction between two projections at the same depth
  must be witnessed by the order at some later depth.
* **S**. Every numbered functional total on G has the degree of a
  projection at some depth.
* **N**. No numbered functional computes 0′ from G.

The proof of `sigma_three_initial_segment_le` uses **D** and **S**.
We can therefore leave **N** out of the priority construction.

[RoomRoutes.lean](LatticeInitialSegments/RoomRoutes.lean) proves that
the physical image computed immediately from a covered stack is eventually
visible in the corresponding composite log. Using this,
[LIS.Full.Splitting.Cover.splitting](LatticeInitialSegments/RoomCapture.lean)
derives **S** if every functional settles. A divergence cone must recur
at arbitrarily long commitments, or the same writer must recur there
and occur in the surviving route at its depth. Younger frames may vary.
The proof recovers coverage and the required factor through the older
route from these occurrences.

### Splitting on the changing diagram

[PriorityProgram.lean](LatticeInitialSegments/PriorityProgram.lean)
interleaves diagram scans with the splitting requirements. Depth e+1
holds a switch followed by the current outcome for functional e. On a
fresh switch or a corrected bit the controller starts at the top of the
child lattice. On a clean resume the strategy selects a nonempty word
and requests room for it. Success commits the word. On interruption
the controller keeps the issuer's switch and older frames, discards
younger attempts and uses the reply to start at a strictly smaller label
or fix a divergence cone.

* [PriorityScan.lean](LatticeInitialSegments/PriorityScan.lean) recovers
  an input for the current stem through the retained frames.
  [AttemptCut.lean](LatticeInitialSegments/AttemptCut.lean) locates the
  exact attempt named by a recursive refusal.
  [Drives.advance](LatticeInitialSegments/PriorityAdvance.lean) proves
  each round of the computable scheduler reaches a later sound stage.
* [RankedStability.lean](LatticeInitialSegments/RankedStability.lean)
  extends the finite injury argument. A diagram correction can reset
  the rank. While the bit stays fixed, an interruption must lower it.
  A live attempt at k has rank 1 + |↓k|, and divergence has rank zero.
  The entire saved entry at each true depth eventually persists.
* [RankedRounds.lean](LatticeInitialSegments/RankedRounds.lean) derives
  unbounded growth, recurrence, fusion and **S** from these local rules.
  [PriorityTraversal.lean](LatticeInitialSegments/PriorityTraversal.lean)
  proves `LIS.Full.Splitting.Priority.scheduler_splitting` for the
  policy that always selects the letter zero. Its range theorem
  `LIS.Full.Splitting.Priority.projections` applies to every nontrivial
  Σ⁰₃-presentable bounded upper semilattice.

### Diagonalization on growing trees

At depth n+1, the request (i, e, a, b) tests a proposed reduction
Ψₑ from the b-projection to the a-projection at saved depth i.
If the transported labels still satisfy a ≰ b,
[DiagonalLetters.lean](LatticeInitialSegments/DiagonalLetters.lean)
computably selects two letters u and w that agree modulo b and differ
modulo a. Let Q be the part of the stack mapping the current source
back to the source at depth i.

[DiagonalQuery.lean](LatticeInitialSegments/DiagonalQuery.lean) asks
one question about the growing log of Q. Is there a legal extension uz
and a coordinate y where the a-projections of Q(u) and Q(w) differ,
such that Ψₑ on the b-projection of Q(uz) gives the a-value of Q(u) at y?

* With a witness, choose wz. The common suffix preserves agreement
  modulo b. The computation persists with the wrong a-value.
* Provisionally choose u if no witness has appeared. If the answer stays
  negative and Q becomes total, a correct reduction on the resulting
  path would give a finite witness at a distinguishing coordinate.

[DiagonalProgram.lean](LatticeInitialSegments/DiagonalProgram.lean)
asks before requesting room for the selected word.
[DiagonalPoll.lean](LatticeInitialSegments/DiagonalPoll.lean) proves
that a later witness restores the original stack and changes the choice.
An interruption leaves the round unfinished and uses the same decrease
in rank as before.

[DiagonalRoute.lean](LatticeInitialSegments/DiagonalRoute.lean) isolates
the intervening frames. For a completed round whose entries persist,
[DiagonalSurvival.lean](LatticeInitialSegments/DiagonalSurvival.lean)
proves that Q is total and carries the current path to the saved one.
Only here do we need totality.
[DiagonalCertificate.lean](LatticeInitialSegments/DiagonalCertificate.lean)
then recovers the forcing certificate for either lasting answer.
Thus if Ψₑ really computes the a-projection, the order a ≤ b must hold
at a finite later depth. [DiagonalReflection.lean](LatticeInitialSegments/DiagonalReflection.lean)
derives **D** without assuming that noncomparisons persist.

[`Diag.scheduler_requirements`](LatticeInitialSegments/DiagonalRounds.lean)
proves **D** and **S** for the same run.
[FullInitialSegment.lean](LatticeInitialSegments/FullInitialSegment.lean)
applies the result to the diagram obtained from the presentation.

### Getting the strict bound

[WithTopPresentation.lean](LatticeInitialSegments/WithTopPresentation.lean)
preserves the complexity of the presentation when adjoining a new top.
Name 0 denotes the new element and name i+1 denotes the old name i.
Realize this enlarged semilattice as [0, h] with h ≤ 0′. The image g of
the old top satisfies g < h, and the elements below or equal to g are
exactly the images of the original elements.
[StrictInitialSegment.lean](LatticeInitialSegments/StrictInitialSegment.lean)
restricts the isomorphism to get L ≅ [0, g] with g < 0′.

## Separate question about the limit algebra

The finite homogeneity maps used in forcing need only be defined on the
current alphabet. Applying the separate congruence theorem to the limit
would require global endomorphisms or an additional extension argument.

## Build

With the pinned Lean toolchain and Mathlib v4.37.0, run

```sh
lake exe cache get
lake build
```
