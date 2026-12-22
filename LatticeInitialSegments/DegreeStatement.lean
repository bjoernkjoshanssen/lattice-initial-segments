module
public import LatticeInitialSegments.JumpPresentation

/-! The jump and presentability are independent of the chosen representative.
State the initial segment theorem entirely in terms of total degrees. -/
@[expose] public section
namespace LIS
open scoped Computability
open Guess

namespace Post
variable {X Y : RealSeq}

theorem CE.mono {P : ℕ → Prop} (h : CE X P) (le : degree X ≤ degree Y) : CE Y P := by
  obtain ⟨f,hf,e⟩ := h
  exact ⟨f,RecursiveIn.iff_nat.mp (TuringReducible.trans (RecursiveIn.iff_nat.mpr hf)
    ((degree_le _ _).mp le)),e⟩

theorem jump_mono (le : degree X ≤ degree Y) : degree (jump X) ≤ degree (jump Y) := by
  obtain ⟨e,d⟩ := ((halt_ce X).mono le).index
  have o : Rec (jump Y) (jump Y) := .oracle _ (by simp)
  apply (degree_le _ _).mpr
  apply RecursiveIn.iff_nat.mpr
  refine (Oracle.comp o (Oracle.liftComp (Primrec₂.natPair.comp (.const e) .id).to_comp)).of_eq ?_
  intro i
  by_cases h : Halt X i
  · simp [oracle,jump,h,(d i).mp h]
  · simp [oracle,jump,h,mt (d i).mpr h]

theorem representative (x : TotalDegree) : ∃ X, degree X = x := by
  obtain ⟨X,e⟩ := x.property
  exact ⟨X,Subtype.ext e⟩

noncomputable def degreeJump (x : TotalDegree) := degree (jump (representative x).choose)

@[simp] theorem degreeJump_degree (X : RealSeq) : degreeJump (degree X) = degree (jump X) := by
  have h := (representative (degree X)).choose_spec
  exact le_antisymm (jump_mono h.le) (jump_mono h.ge)

end Post
open Post
variable {L : Type} [SemilatticeSup L] [BoundedOrder L]

def SigmaTwoPresentable (x : TotalDegree) (L : Type) [SemilatticeSup L] [BoundedOrder L] :=
  ∃ X, degree X = x ∧ Nonempty (JumpPresentation X L)

theorem presentation_at {X : RealSeq} :
    SigmaTwoPresentable (degree X) L ↔ Nonempty (JumpPresentation X L) := by
  refine ⟨?_,fun h => ⟨_,rfl,h⟩⟩
  rintro ⟨Y,e,⟨S⟩⟩
  have h := jump_mono e.le
  exact ⟨⟨S.val,S.onto,S.join,S.join_spec,S.order_ce.mono h,
    of_graph_ce ((graph_ce S.join_rec).mono h)⟩⟩

/-- Theorem 1.1 for total Turing degrees. -/
theorem lattice_initial_segments {x : TotalDegree}
    (low : degreeJump (degreeJump (degree zero)) ≤ x)
    (S : SigmaTwoPresentable x L) :
    ∃ g : TotalDegree, g < x ∧ Nonempty (L ≃o Set.Iic g) := by
  obtain ⟨X,rfl,⟨T⟩⟩ := S
  simp only [degreeJump_degree] at low
  obtain ⟨G,h,e⟩ := theorem11 low T
  exact ⟨degree G,h,e⟩

end LIS
