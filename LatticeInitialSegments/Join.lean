module
public import LatticeInitialSegments.Projection

/-! The join computation in Lemma 3.2, using pointwise natural pairing. -/
@[expose] public section
namespace LIS
open scoped Computability

def paired (X Y : RealSeq) : RealSeq := fun n => Nat.pair (X n) (Y n)

theorem pointwise_reduce {X Y : RealSeq} {f : ℕ →. ℕ} (c : Partrec f)
    (h : ∀ n, Y n ∈ f (X n)) : oracle Y ≤ᵀ oracle X := by
  have a : Nat.RecursiveIn {oracle X} f := RecursiveIn.iff_nat.mp c.recursiveIn
  have b : Nat.RecursiveIn {oracle X} (oracle X) := .oracle _ (by simp)
  apply RecursiveIn.iff_nat.mpr
  refine (a.comp b).of_eq_tot (g := Y) ?_
  intro n
  exact Part.mem_bind_iff.mpr ⟨X n,Part.mem_some_iff.mpr rfl,h n⟩

theorem paired_le {X Y Z : RealSeq} (h : oracle X ≤ᵀ oracle Z) (g : oracle Y ≤ᵀ oracle Z) :
    oracle (paired X Y) ≤ᵀ oracle Z := by
  apply RecursiveIn.iff_nat.mpr
  refine ((RecursiveIn.iff_nat.mp h).pair (RecursiveIn.iff_nat.mp g)).of_eq ?_
  intro n
  simp only [oracle,paired,Part.map_eq_map,Part.map_some]
  exact (pure_seq (f := Part) (Nat.pair (X n)) (Part.some (Y n))).trans (Part.map_some _ _)

theorem paired_lub (X Y : RealSeq) :
    oracle X ≤ᵀ oracle (paired X Y) ∧ oracle Y ≤ᵀ oracle (paired X Y) ∧
    ∀ Z, oracle X ≤ᵀ oracle Z → oracle Y ≤ᵀ oracle Z → oracle (paired X Y) ≤ᵀ oracle Z := by
  refine ⟨pointwise_reduce Code.size_pr.to_comp.partrec ?_,
    pointwise_reduce Code.bits_pr.to_comp.partrec ?_,fun _ => paired_le⟩
  · intro n
    apply Part.mem_some_iff.mpr
    simp [Code.size,paired]
  · intro n
    apply Part.mem_some_iff.mpr
    simp [Code.bits,paired]

namespace Code.Presentation
variable {L : Type} [Lattice L] [BoundedOrder L] [Finite L] [Nontrivial L]
  {d : ℕ} (P : Presentation L d)

theorem projection_join (k l : L) (X : RealSeq) :
    oracle (P.unionTable.proj (k ⊔ l) X) ≡ᵀ
      oracle (paired (P.unionTable.proj k X) (P.unionTable.proj l X)) := by
  refine ⟨?_,paired_le (P.projection_mono le_sup_left X) (P.projection_mono le_sup_right X)⟩
  let code := fun y => Nat.pair (P.unionTable.rep k y) (P.unionTable.rep l y)
  have c : Computable code :=
    Primrec₂.natPair.to_comp.comp (P.rep_comp k) (P.rep_comp l)
  let test := fun (a y : ℕ) => Part.some (decide (code y = a))
  have chk : Partrec₂ test :=
    (Primrec.eq.decide.to_comp.comp (c.comp Computable.snd) Computable.fst).partrec
  have search : Partrec fun a => Nat.rfind (test a) := Partrec.rfind chk
  have post : Partrec fun a => Part.map (P.unionTable.rep (k ⊔ l)) (Nat.rfind (test a)) :=
    search.map (g := fun _ => P.unionTable.rep (k ⊔ l))
      ((P.rep_comp _).comp Computable.snd)
  apply pointwise_reduce post
  intro n
  have dom : (Nat.rfind (test (code (X n)))).Dom :=
    Nat.rfind_dom.mpr ⟨X n,by simp [test],fun _ => trivial⟩
  obtain ⟨y,hy⟩ := Part.dom_iff_mem.mp dom
  have e : code y = code (X n) := by
    have g := Nat.rfind_spec hy
    simpa [test,Part.mem_some_iff,eq_comm] using g
  have both := congrArg Nat.unpair e
  simp only [code,Nat.unpair_pair,Prod.mk.injEq] at both
  refine (Part.mem_map_iff _).mpr ⟨y,hy,?_⟩
  exact (P.unionTable.rep_eq _ _ _).mpr ((P.unionTable.laws.join _ _ _ _).mpr
    ⟨(P.unionTable.rep_eq _ _ _).mp both.1,(P.unionTable.rep_eq _ _ _).mp both.2⟩)

end Code.Presentation
end LIS
