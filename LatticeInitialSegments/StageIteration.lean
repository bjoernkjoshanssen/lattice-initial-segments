module
public import LatticeInitialSegments.InitialSegment

/-! Iterating one partial oracle procedure on valid state descriptions.
The first coordinate of each description is the encoded committed root.
No totality on malformed inputs or effective stabilization is needed. -/
@[expose] public section
namespace LIS.Guess
open Encodable
open scoped Computability

structure Implementation (X : RealSeq) (R : Test) (req : Requirement) where
  valid : State → ℕ → Prop
  root : ∀ x n, valid x n → n.unpair.1 = encode x.current.root
  start : ℕ
  init : valid initialState start
  step : ℕ →. ℕ
  recursive : RecursiveIn {oracle X} step
  progress : ∀ t x n, valid x n → ∃ y m, m ∈ step (Nat.pair t n) ∧
    valid y m ∧ Step R req t x y

namespace Implementation
variable {X : RealSeq} {R : Test} {req : Requirement} (P : Implementation X R req)

abbrev Config := {z : State × ℕ // P.valid z.1 z.2}

theorem advance (t : ℕ) (z : P.Config) :
    ∃ u : P.Config, u.val.2 ∈ P.step (Nat.pair t z.val.2) ∧ Step R req t z.val.1 u.val.1 := by
  obtain ⟨y,m,h,g,e⟩ := P.progress t _ _ z.property
  exact ⟨⟨(y,m),g⟩,h,e⟩

noncomputable def config : ℕ → P.Config :=
  Nat.rec ⟨(initialState,P.start),P.init⟩ (fun t z => (P.advance t z).choose)

noncomputable def trace : Trace R req where
  state t := (P.config t).val.1
  init := rfl
  next t := (P.advance t (P.config t)).choose_spec.2

theorem codes :
    Nat.RecursiveIn {oracle X} (oracle fun t => (P.config t).val.2) := by
  have base := Oracle.liftComp (X := X) (Computable.const (α := ℕ) P.start)
  have arg := Oracle.liftComp (X := X) (Primrec₂.natPair.comp (.const 0) Primrec.id).to_comp
  have body := (RecursiveIn.iff_nat.mp P.recursive).comp
    (Oracle.liftComp (X := X) Code.bits_pr.to_comp)
  refine ((base.prec body).comp arg).of_eq ?_
  intro t
  simp only [oracle,Part.bind_eq_bind,Part.bind_some,Nat.unpair_pair,id_eq,Code.bits]
  induction t with
  | zero => rfl
  | succ t ih =>
    simp only [ih,Part.bind_some]
    exact (Part.bind_some _ P.step).trans (Part.eq_some_iff.mpr (P.advance t (P.config t)).choose_spec.1)

theorem roots : oracle (fun t => encode (P.trace.word t)) ≤ᵀ oracle X := by
  apply RecursiveIn.iff_nat.mpr
  refine (Oracle.comp (Oracle.liftComp Code.size_pr.to_comp) P.codes).of_eq ?_
  intro t
  exact congrArg Part.some (P.root _ _ (P.config t).property)

end Implementation

/-- The outstanding stage construction for a fixed oracle. -/
def EffectiveStages (X : RealSeq) :=
  ∀ test : Node → ℕ → Bool, Relative X (fun z : Node × ℕ => test z.1 z.2 = true) →
    ∃ s g, RecursiveIn {oracle halts} s ∧ Diagonal.Procedure s ∧
      RecursiveIn {oracle tot} g ∧ AvoidanceSearch.Procedure g ∧
      Nonempty (Implementation X (fun o n => test o n = true) (allReq s g))

theorem initial_segment_of_stages {X : RealSeq} {L : Type} [SemilatticeSup L] [BoundedOrder L]
    (low : oracle tot ≤ᵀ oracle X) (S : SigmaTwo X L) (eff : EffectiveStages X) :
    ∃ G, degree G < degree X ∧ Nonempty (L ≃o Set.Iic (degree G)) := by
  rcases subsingleton_or_nontrivial L with h|h
  · refine ⟨_,lt_of_le_not_ge (zero_le_degree X) ?_,singleton_segment L⟩
    exact fun le => halts_above_zero (((degree_le _ _).mpr (halts_le_tot.trans low)).trans le)
  obtain ⟨_,_,test,r,⟨iso⟩⟩ := proposition234 S
  obtain ⟨s,g,_,_,_,_,⟨P⟩⟩ := eff test r
  exact ⟨P.trace.g,P.trace.strict_of_roots (all_numbered s g) (halts_le_tot.trans low) P.roots,
    ⟨iso.symm.trans (P.trace.segment (all_diagonal s g) (all_numbered s g))⟩⟩

end LIS.Guess
