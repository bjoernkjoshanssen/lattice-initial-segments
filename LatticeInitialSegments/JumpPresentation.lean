module
public import LatticeInitialSegments.JumpGraph
public import LatticeInitialSegments.TotalityDegree
public import LatticeInitialSegments.EffectiveStages

/-! Definition 2.30 and Theorem 1.1. The surjection onto L presents the
quotient directly. The preorder on names is the pullback of ≤, so mutual
comparison identifies exactly the names with equal values. -/
@[expose] public section
namespace LIS.Guess
open Post Encodable

variable {X : RealSeq} {L : Type} [SemilatticeSup L] [BoundedOrder L]

def nameOrder (v : ℕ → L) (i : ℕ) := v i.unpair.1 ≤ v i.unpair.2
def operation (j : ℕ → ℕ → ℕ) (i : ℕ) := j i.unpair.1 i.unpair.2

structure JumpPresentation (X : RealSeq) (L : Type) [SemilatticeSup L] [BoundedOrder L] where
  val : ℕ → L
  onto : Function.Surjective val
  join : ℕ → ℕ → ℕ
  join_spec : ∀ a b, val (join a b) = val a ⊔ val b
  order_ce : CE (jump X) (nameOrder val)
  join_rec : Rec (jump X) (operation join)

private theorem matrix {A : Type} [Primcodable A] [Inhabited A] {f : RealSeq}
    (h : Rec X f) {k : A → ℕ} (hk : Primrec k) : Relative X (fun a => f (k a) = 0) := by
  refine ⟨_,Oracle.comp (Oracle.liftComp flip_pr.to_comp)
    (Oracle.comp h (Oracle.liftComp (hk.comp unpack_pr).to_comp)),fun a => ?_⟩
  simp [flipZero]

theorem JumpPresentation.normal (S : JumpPresentation X L) :
    ∃ T : SigmaTwo X L, T.val = S.val ∧ T.join = S.join := by
  obtain ⟨f,hf,d⟩ := of_jump S.order_ce
  obtain ⟨g,hg,e⟩ := of_jump (graph_ce S.join_rec)
  let v := fun z : ℕ × ℕ × ℕ × ℕ => Nat.pair (Nat.pair z.1 z.2.1) (encode z.2.2)
  let u := fun z : ℕ × ℕ × ℕ × ℕ × ℕ =>
    Nat.pair (Nat.pair (Nat.pair z.1 z.2.1) z.2.2.1) (encode z.2.2.2)
  have pv : Primrec v := Primrec₂.natPair.comp (Primrec₂.natPair.comp .fst (.comp .fst .snd))
    (Primrec.encode.comp (.comp .snd .snd))
  have pu : Primrec u := Primrec₂.natPair.comp
    (Primrec₂.natPair.comp (Primrec₂.natPair.comp .fst (.comp .fst .snd))
      (.comp .fst (.comp .snd .snd))) (Primrec.encode.comp (.comp .snd (.comp .snd .snd)))
  refine ⟨⟨S.val,S.onto,S.join,S.join_spec,_,_,?_,?_,matrix hf pv,matrix hg pu⟩,rfl,rfl⟩
  · intro a b
    simpa [nameOrder,v,encode_prod_val] using d (Nat.pair a b)
  · intro a b c
    simpa [graph,operation,u,encode_prod_val] using e (Nat.pair (Nat.pair a b) c)

private theorem fromMatrix {A : Type} [Primcodable A] {p : A → Prop}
    (h : Relative X p) {k : ℕ → A} (hk : Primrec k) {P : ℕ → Prop}
    (d : ∀ i, P i ↔ ∃ n, ∀ z, p (k (Nat.pair i (Nat.pair n z)))) : CE (jump X) P := by
  obtain ⟨f,hf,e⟩ := h
  have c : Primrec (fun n : ℕ => if n = 1 then 0 else 1) :=
    Primrec.ite (Primrec.eq.comp .id (.const 1)) (.const 0) (.const 1)
  apply to_jump
  refine ⟨_,Oracle.comp (Oracle.liftComp c.to_comp)
    (Oracle.comp hf (Oracle.liftComp (Primrec.encode.comp hk).to_comp)),fun i => ?_⟩
  simp [e,d]

theorem SigmaTwo.presentation (S : SigmaTwo X L) :
    ∃ T : JumpPresentation X L, T.val = S.val ∧ T.join = S.join := by
  let v := fun i : ℕ => (i.unpair.1.unpair.1,i.unpair.1.unpair.2,i.unpair.2.unpair)
  let u := fun i : ℕ => (i.unpair.1.unpair.1.unpair.1,i.unpair.1.unpair.1.unpair.2,
    i.unpair.1.unpair.2,i.unpair.2.unpair)
  have pv : Primrec v := (Code.size_pr.comp Code.size_pr).pair
    ((Code.bits_pr.comp Code.size_pr).pair (.comp .unpair Code.bits_pr))
  have pu : Primrec u := (Code.size_pr.comp (Code.size_pr.comp Code.size_pr)).pair
    ((Code.bits_pr.comp (Code.size_pr.comp Code.size_pr)).pair
      ((Code.bits_pr.comp Code.size_pr).pair (.comp .unpair Code.bits_pr)))
  refine ⟨⟨S.val,S.onto,S.join,S.join_spec,fromMatrix S.order_rel pv ?_,
    of_graph_ce (fromMatrix S.graph_rel pu ?_)⟩,rfl,rfl⟩
  · intro i
    simp [v,nameOrder,S.order]
  · intro i
    simp [u,Post.graph,operation,S.graph]

theorem presentation_iff : Nonempty (JumpPresentation X L) ↔ Nonempty (SigmaTwo X L) :=
  ⟨fun ⟨S⟩ => ⟨S.normal.choose⟩,fun ⟨S⟩ => ⟨S.presentation.choose⟩⟩

end LIS.Guess

namespace LIS
open Post Guess

/-- Theorem 1.1 (Theorem 4.1), with the jump-based presentation of Definition 2.30. -/
theorem theorem11 {X : RealSeq} {L : Type} [SemilatticeSup L] [BoundedOrder L]
    (low : degree (jump (jump zero)) ≤ degree X) (S : JumpPresentation X L) :
    ∃ G, degree G < degree X ∧ Nonempty (L ≃o Set.Iic (degree G)) := by
  rw [← tot_degree] at low
  exact initial_segment ((degree_le _ _).mp low) S.normal.choose

end LIS
