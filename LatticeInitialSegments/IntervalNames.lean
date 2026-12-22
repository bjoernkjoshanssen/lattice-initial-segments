module
public import LatticeInitialSegments.IntervalQueries

/-! Repeated names avoid enumerating the indices above the lower endpoint.
Normalize to a total index, then pair with a fixed representative of a. -/
@[expose] public section
namespace LIS.Interval
open Post FiniteUse Guess

structure Names (a : TotalDegree) (B : RealSeq) where
  code : ℕ → ℕ
  effective : Rec (jump (jump B)) code
  seq : ℕ → RealSeq
  computes : ∀ i, (numbered (code i)).Computes B (seq i)
  lower : ∀ i, a ≤ degree (seq i)
  exact_degree : ∀ {i Y}, (numbered i).Computes B Y → a ≤ degree Y →
    degree (seq i) = degree Y

theorem names {a : TotalDegree} {B : RealSeq} (h : a ≤ degree B) : Nonempty (Names a B) := by
  obtain ⟨A,rfl⟩ := representative a
  obtain ⟨d,hd⟩ := represents ((degree_le _ _).mp h)
  obtain ⟨f,hf,t,e⟩ := normalize B d (total_iff.mpr ⟨_,hd⟩)
  choose X u using fun i => total_iff.mp (t i)
  obtain ⟨j,hj,g⟩ := join_index
  have c := Oracle.comp (Oracle.liftComp hj.to_comp)
    (Oracle.pair (Oracle.liftComp (Computable.const d)) hf)
  refine ⟨⟨_,c,fun i => combine A (X i),fun i => g hd (u i),?_,?_⟩⟩
  · intro i
    rw [degree_combine]
    exact le_sup_left
  · intro i Y y l
    have q := u i
    rw [e i (total_iff.mpr ⟨_,y⟩)] at q
    have eq : X i = Y := by
      funext n
      obtain ⟨s,p⟩ := q n
      exact Functional.unique y p
    rw [degree_combine,eq,sup_eq_right.mpr l]

namespace Names
variable {a : TotalDegree} {B : RealSeq} (N : Names a B)

def val (i : ℕ) : Set.Icc a (degree B) :=
  ⟨degree (N.seq i),N.lower i,(degree_le _ _).mpr (N.computes i).reduces⟩

theorem onto : Function.Surjective N.val := by
  rintro ⟨x,l,h⟩
  obtain ⟨X,rfl⟩ := representative x
  obtain ⟨i,t⟩ := represents ((degree_le _ _).mp h)
  exact ⟨i,Subtype.ext (N.exact_degree t l)⟩

theorem both : Rec (jump (jump B))
    (fun z : ℕ => Nat.pair (N.code z.unpair.1) (N.code z.unpair.2)) :=
  Oracle.pair (Oracle.comp N.effective (Oracle.liftComp Code.size_pr.to_comp))
    (Oracle.comp N.effective (Oracle.liftComp Code.bits_pr.to_comp))

theorem joins : ∃ j : ℕ → ℕ → ℕ, Rec (jump (jump B)) (operation j) ∧
    ∀ i k, N.val (j i k) = N.val i ⊔ N.val k := by
  obtain ⟨f,hf,t⟩ := join_index
  have r := Oracle.comp (Oracle.liftComp hf.to_comp) N.both
  refine ⟨fun i k => f (Nat.pair (N.code i) (N.code k)),
    r,fun i k => ?_⟩
  have h : a ≤ degree (combine (N.seq i) (N.seq k)) := by
    rw [degree_combine]
    exact (N.lower i).trans le_sup_left
  exact Subtype.ext ((N.exact_degree (t (N.computes i) (N.computes k)) h).trans
    (degree_combine _ _))

theorem order : CE (jump (jump B)) (nameOrder N.val) := by
  obtain ⟨q,hq,d⟩ := good_query B
  have arg := Oracle.pair (Oracle.comp N.both (Oracle.liftComp Code.size_pr.to_comp))
    (Oracle.liftComp Code.bits_pr.to_comp)
  apply exists_ce (Oracle.comp (Oracle.liftComp flip_pr.to_comp) (Oracle.comp hq arg))
  intro i
  change _ ↔ ∃ k, flipZero (q (Nat.pair (Nat.pair (N.code (Nat.pair i k).unpair.1.unpair.1)
    (N.code (Nat.pair i k).unpair.1.unpair.2)) (Nat.pair i k).unpair.2)) = 0
  simp [flipZero,← d]
  change degree (N.seq i.unpair.1) ≤ degree (N.seq i.unpair.2) ↔ _
  rw [degree_le]
  constructor
  · intro h
    obtain ⟨k,p⟩ := represents h
    exact ⟨k,(good_iff (N.computes _) (N.computes _)).mpr p⟩
  · rintro ⟨k,p⟩
    exact ((good_iff (N.computes _) (N.computes _)).mp p).reduces

end Names
end LIS.Interval
