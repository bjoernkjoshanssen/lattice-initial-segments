module
public import LatticeInitialSegments.IntervalTest

/-! Two queries to the double jump, totality and correctness of a
reduction. In both cases the negative answer is Σ₂ in the base oracle. -/
@[expose] public section
namespace LIS.Interval
open Post FiniteUse

def Total (B : RealSeq) (e : ℕ) := ∀ i, Halt B (Nat.pair e i)

theorem total_iff {B : RealSeq} {e : ℕ} :
    Total B e ↔ ∃ X, (numbered e).Computes B X := by
  simp only [Total,Halt,hit_iff,Nat.unpair_pair]
  constructor
  · intro h
    choose n a t using h
    exact ⟨a,fun i => ⟨n i,t i⟩⟩
  · rintro ⟨X,h⟩ i
    obtain ⟨n,t⟩ := h i
    exact ⟨n,_,t⟩

theorem total_query (B : RealSeq) :
    ∃ f, Rec (jump (jump B)) f ∧ ∀ i, ¬ Total B i ↔ f i = 0 := by
  apply CE.query
  apply to_jump
  have c : Primrec (fun z : ℕ => Nat.pair z.unpair.1 z.unpair.2.unpair.1) :=
    Primrec₂.natPair.comp Code.size_pr (Code.size_pr.comp Code.bits_pr)
  have h := recPrefix c.to_comp (Code.bits_pr.comp Code.bits_pr).to_comp hit_pr.to_comp B
  refine ⟨_,Oracle.comp (Oracle.liftComp flip_pr.to_comp) h,fun i => ?_⟩
  simp [Total,Halt,Code.bits,flipZero]

def arg (z : ℕ) : ℕ × ℕ × ℕ × ℕ × ℕ :=
  (z.unpair.1.unpair.1.unpair.1,z.unpair.1.unpair.1.unpair.2,z.unpair.1.unpair.2,
    z.unpair.2.unpair.1,z.unpair.2.unpair.2.unpair.1)

def verify (z : ℕ) (w : Word) :=
  let t := arg z
  if check (t.1,t.2.1,t.2.2.1,t.2.2.2.1,t.2.2.2.2,w) = true then 1 else 0

theorem verify_pr : Primrec₂ verify := by
  have a : Primrec arg := (Code.size_pr.comp (Code.size_pr.comp Code.size_pr)).pair
    ((Code.bits_pr.comp (Code.size_pr.comp Code.size_pr)).pair
    ((Code.bits_pr.comp Code.size_pr).pair ((Code.size_pr.comp Code.bits_pr).pair
    (Code.size_pr.comp (Code.bits_pr.comp Code.bits_pr)))))
  have t := a.comp (Primrec.fst (β := Word))
  have u := Primrec.snd.comp t
  have v := Primrec.snd.comp u
  have r := Primrec.snd.comp v
  have c := check_pr.comp ((Primrec.fst.comp t).pair ((Primrec.fst.comp u).pair
    ((Primrec.fst.comp v).pair ((Primrec.fst.comp r).pair ((Primrec.snd.comp r).pair .snd)))))
  exact Primrec.ite (Primrec.eq.comp c (.const true)) (.const 1) (.const 0)

theorem good_query (B : RealSeq) :
    ∃ f, Rec (jump (jump B)) f ∧ ∀ i, ¬ Good B i ↔ f i = 0 := by
  apply CE.query
  apply to_jump
  have s := Code.bits_pr.comp (Code.bits_pr.comp Code.bits_pr)
  refine ⟨_,recPrefix Computable.id s.to_comp verify_pr.to_comp B,fun i => ?_⟩
  simp [Good,verify,arg,Code.bits]

/-- Replace non-total indices by a fixed index. -/
theorem normalize (B : RealSeq) (d : ℕ) (hd : Total B d) :
    ∃ f, Rec (jump (jump B)) f ∧ (∀ i, Total B (f i)) ∧ ∀ i, Total B i → f i = i := by
  obtain ⟨q,hq,e⟩ := total_query B
  let pick := fun n : ℕ => if n.unpair.1 = 0 then d else n.unpair.2
  have c : Primrec pick :=
    Primrec.ite (Primrec.eq.comp Code.size_pr (.const 0)) (.const d) Code.bits_pr
  refine ⟨_,Oracle.comp (Oracle.liftComp c.to_comp) (Oracle.pair hq
    (Oracle.liftComp Computable.id)),?_,?_⟩
  · intro i
    by_cases h : Total B i <;> simp [pick,← e,h,hd]
  · intro i h
    simp [pick,← e,h]

end LIS.Interval
