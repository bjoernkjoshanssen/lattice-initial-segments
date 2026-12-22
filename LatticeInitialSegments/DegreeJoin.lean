module
public import LatticeInitialSegments.DegreeStatement
public import Mathlib.Order.LatticeIntervals

/-! Pointwise pairing realizes the supremum of two total Turing degrees.
The pairing operation compiles uniformly on indices of oracle functionals. -/
@[expose] public section
namespace LIS
open Post FiniteUse Encodable
open scoped Computability

def combine (X Y : RealSeq) : RealSeq := fun i => Nat.pair (X i) (Y i)

theorem combine_lub (X Y : RealSeq) :
    IsLUB {degree X, degree Y} (degree (combine X Y)) := by
  have o : Rec (combine X Y) (combine X Y) := .oracle _ (by simp)
  constructor
  · rintro _ (rfl|h)
    · apply (degree_le _ _).mpr
      exact RecursiveIn.iff_nat.mpr ((Oracle.comp (Oracle.liftComp Code.size_pr.to_comp) o).of_eq
        (fun i => by simp [oracle,Code.size,combine]))
    · obtain rfl := Set.mem_singleton_iff.mp h
      apply (degree_le _ _).mpr
      exact RecursiveIn.iff_nat.mpr ((Oracle.comp (Oracle.liftComp Code.bits_pr.to_comp) o).of_eq
        (fun i => by simp [oracle,Code.bits,combine]))
  · intro z h
    obtain ⟨Z,rfl⟩ := representative z
    have a := (degree_le X Z).mp (h (by simp))
    have b := (degree_le Y Z).mp (h (by simp))
    exact (degree_le _ _).mpr (RecursiveIn.iff_nat.mpr
      (Oracle.pair (RecursiveIn.iff_nat.mp a) (RecursiveIn.iff_nat.mp b)))

noncomputable instance : SemilatticeSup TotalDegree :=
  SemilatticeSup.ofIsLUB (fun a b =>
    degree (combine (representative a).choose (representative b).choose)) (by
      intro a b
      have h := combine_lub (representative a).choose (representative b).choose
      rw [(representative a).choose_spec,(representative b).choose_spec] at h
      exact h)

theorem degree_combine (X Y : RealSeq) : degree (combine X Y) = degree X ⊔ degree Y :=
  (combine_lub X Y).unique isLUB_pair

instance : OrderBot TotalDegree where
  bot := degree Post.zero
  bot_le x := by obtain ⟨X,rfl⟩ := representative x; exact zero_le_degree X

namespace Interval
def pairRun (n : ℕ) (z : ℕ × Word) : Part ℕ :=
  (Part.ofOption ((numbered n.unpair.1).eval z)).bind fun a =>
    Part.map (Nat.pair a) (Part.ofOption ((numbered n.unpair.2).eval z))

theorem pairRun_rec : Partrec₂ pairRun := by
  have a := Computable.ofOption (numbered_pr.to_comp.comp
    ((Code.size_pr.to_comp.comp Computable.fst).pair .snd))
  have b := Computable.ofOption (numbered_pr.to_comp.comp
    ((Code.bits_pr.to_comp.comp Computable.fst).pair .snd))
  have g : Computable₂ (fun (z : Input × ℕ) b => Nat.pair z.2 b) :=
    Primrec₂.natPair.to_comp.comp (Computable.snd.comp .fst) .snd
  have d := (b.comp (Computable.fst (β := ℕ))).map g
  exact a.bind d.to₂

def Joins (j : ℕ → ℕ) := ∀ {e f : ℕ} {B X Y : RealSeq},
    (numbered e).Computes B X → (numbered f).Computes B Y →
    (numbered (j (Nat.pair e f))).Computes B (combine X Y)

theorem join_index : ∃ j, Primrec j ∧ Joins j := by
  obtain ⟨c,hc⟩ := Nat.Partrec.Code.exists_code.mp (Partrec.bind_decode₂_iff.mp pairRun_rec)
  let j := fun n => encode (c.curry n)
  have imp (n : ℕ) : Implements (j n) (pairRun n) := by
    intro z
    rw [show j n = _ from rfl,Denumerable.ofNat_encode,Nat.Partrec.Code.eval_curry,
      ← encode_nat n,← encode_prod_val,hc]
    simp only [decode₂_encode,Part.coe_some,Part.bind_some]
    exact Part.map_id' encode_nat _
  refine ⟨j,Primrec.encode.comp (Nat.Partrec.Code.primrec₂_curry.comp (.const c) .id),?_⟩
  intro e f B X Y a b i
  obtain ⟨l,u⟩ := a i
  obtain ⟨m,v⟩ := b i
  have r : combine X Y i ∈ pairRun (Nat.pair e f) (i,initial B (max l m)) := by
    simp only [pairRun,Nat.unpair_pair,Part.mem_bind_iff,Part.mem_map_iff,Part.mem_ofOption]
    exact ⟨_,(numbered e).persists (initial_prefix B (le_max_left _ _)) u,
      _,(numbered f).persists (initial_prefix B (le_max_right _ _)) v,rfl⟩
  obtain ⟨k,w,t⟩ := FiniteUse.halts (X := B) (imp _) r
  obtain ⟨_,q⟩ := sound (X := B) (imp (Nat.pair e f)) t
  simp only [pairRun,Nat.unpair_pair,Part.mem_bind_iff,Part.mem_map_iff,Part.mem_ofOption] at q
  obtain ⟨x,hx,y,hy,rfl⟩ := q
  rw [Functional.unique a hx,Functional.unique b hy] at t
  exact ⟨k,t⟩

end Interval
end LIS
