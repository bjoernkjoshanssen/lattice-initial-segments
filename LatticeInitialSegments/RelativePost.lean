module
public import LatticeInitialSegments.RelativeJump

/-! The level-two case of relativized Post's theorem. A witness fixes a
finite oracle use and a stage from which the bounded computation succeeds.
We need only pointwise stabilization on the finitely many queried bits. -/
@[expose] public section
namespace LIS.Post
open Encodable

def Sigma2 (X : RealSeq) (P : ℕ → Prop) :=
  ∃ f, Rec X f ∧ ∀ i, P i ↔ ∃ n, ∀ z, f (Nat.pair i (Nat.pair n z)) = 0

def approx (k : ℕ) (w : Word) := (List.range k).map fun i => hit i w

theorem approx_pr : Primrec₂ approx :=
  Primrec.list_map (g := fun (z : ℕ × Word) i => hit i z.2)
    (.comp .list_range .fst) (hit_pr.comp .snd (.comp .snd .fst))

theorem settle (X : RealSeq) (k : ℕ) :
    ∃ s, ∀ t ≥ s, approx k (initial X t) = initial (jump X) k := by
  induction k with
  | zero => exact ⟨0,by simp [approx,initial]⟩
  | succ k ih =>
    obtain ⟨s,h⟩ := ih
    obtain ⟨u,g⟩ := stable X k
    refine ⟨max s u,fun t l => ?_⟩
    rw [initial_succ,← h t (by omega)]
    simp [approx,List.range_succ,g t (by omega)]

def stage (n : ℕ) := n.unpair.2.unpair.1.unpair.2 + n.unpair.2.unpair.2
def test (e n : ℕ) (w : Word) :=
  hit (Nat.pair e n.unpair.1) (approx n.unpair.2.unpair.1.unpair.1 w)

theorem test_pr (e : ℕ) : Primrec₂ (test e) :=
  hit_pr.comp (Primrec₂.natPair.comp (.const e) (Code.size_pr.comp .fst))
    (approx_pr.comp (Code.size_pr.comp (Code.size_pr.comp (Code.bits_pr.comp .fst))) .snd)

variable {X : RealSeq} {P : ℕ → Prop}

theorem of_jump (h : CE (jump X) P) : Sigma2 X P := by
  obtain ⟨e,d⟩ := h.index
  have b : Primrec stage := Primrec.nat_add.comp
    (Code.bits_pr.comp (Code.size_pr.comp Code.bits_pr)) (Code.bits_pr.comp Code.bits_pr)
  refine ⟨_,recPrefix Computable.id b.to_comp (test_pr e).to_comp X,fun i => ?_⟩
  simp only [d,Halt,test,id_eq,stage,Nat.unpair_pair]
  constructor
  · rintro ⟨k,hk⟩
    obtain ⟨s,t⟩ := settle X k
    refine ⟨Nat.pair k s,fun z => ?_⟩
    simp only [Nat.unpair_pair,t (s+z) (by omega),hk]
  · rintro ⟨n,h⟩
    obtain ⟨s,t⟩ := settle X n.unpair.1
    specialize h s
    rw [t _ (Nat.le_add_left _ _)] at h
    exact ⟨_,h⟩

def flipZero (n : ℕ) := if n = 0 then 1 else 0
theorem flip_pr : Primrec flipZero :=
  Primrec.ite (Primrec.eq.comp .id (.const 0)) (.const 1) (.const 0)

theorem counterexample {f : RealSeq} (hf : Rec X f) :
    CE X (fun j => ∃ z, f (Nat.pair j.unpair.1 (Nat.pair j.unpair.2 z)) ≠ 0) := by
  let arg := fun i : ℕ => Nat.pair i.unpair.1.unpair.1 (Nat.pair i.unpair.1.unpair.2 i.unpair.2)
  have c : Primrec arg := Primrec₂.natPair.comp (Code.size_pr.comp Code.size_pr)
    (Primrec₂.natPair.comp (Code.bits_pr.comp Code.size_pr) Code.bits_pr)
  apply exists_ce (Oracle.comp (Oracle.liftComp flip_pr.to_comp)
      (Oracle.comp hf (Oracle.liftComp c.to_comp)))
  intro j
  simp [arg,flipZero]

theorem to_jump (h : Sigma2 X P) : CE (jump X) P := by
  obtain ⟨f,hf,d⟩ := h
  have bad := counterexample hf
  obtain ⟨g,hg,t⟩ := bad.query
  apply exists_ce (Oracle.comp (Oracle.liftComp flip_pr.to_comp) hg)
  intro i
  simp [d,flipZero,← t]

theorem relative_post : CE (jump X) P ↔ Sigma2 X P := ⟨of_jump,to_jump⟩

end LIS.Post
