module
public import LatticeInitialSegments.Capture

/-! Requirement (N). In the absence of a finite disagreement, a single
successful branch would give an ordinary computable search for K. -/
@[expose] public section
namespace LIS.Guess
namespace Condition
variable {E F : Condition} {K : RealSeq} {Ψ : Functional}

def Avoids (E : Condition) (Ψ : Functional) (K : RealSeq) :=
  ∀ Y, E.tree.Branch Y → ¬ Ψ.Computes Y K

theorem Avoids.mono (h : E.Avoids Ψ K) (r : E.Refines F) : F.Avoids Ψ K := by
  rintro _ ⟨X,hx,rfl⟩
  obtain ⟨_,Q,e⟩ := r.image hx
  exact h _ ⟨_,Q.image_path hx,e⟩

theorem avoid_disagreement {x : Word} (hx : E.src.Legal x) {y a : ℕ}
    (ans : Ψ.eval (y,E.tree.node x) = some a) (ne : a ≠ K y) :
    (E.restrict x hx 0).Avoids Ψ K := by
  intro Y h g
  have e : initial Y (E.restrict x hx 0).root.length = (E.restrict x hx 0).root :=
    Tree.branch_root _ h
  rw [restrict_root] at e
  rw [← e] at ans
  exact ne (Functional.unique g ans)

theorem avoid_agreement (hk : ¬ Computable K)
    (bad : ¬ ∃ x, E.src.Legal x ∧ ∃ y a, Ψ.eval (y,E.tree.node x) = some a ∧ a ≠ K y) :
    E.Avoids Ψ K := by
  intro Y h g
  let R := fun y (w : Word × ℕ) => E.src.Legal w.1 ∧ Ψ.eval (y,E.tree.node w.1) = some w.2
  have test : Checks (@id ℕ) (fun _ (z : ℕ × Word × ℕ) => R z.1 z.2) :=
    (Checks.member Uniform.input.right.left
      (.fixed (E.src.level_comp.comp (Computable.list_length.comp (.comp .fst .snd))))).conj
      (Checks.eq (.fixed (Ψ.comp.comp (Computable.fst.pair
        (E.tree.computable.comp (.comp .fst .snd)))))
        (.fixed (Primrec.option_some.to_comp.comp (.comp .snd .snd))))
  have total (_ : ℕ) (y : ℕ) : ∃ w, R y w := by
    obtain ⟨n,ans⟩ := g y
    obtain ⟨x,hx,p⟩ := E.tree.branch_longer h n
    exact ⟨(x,K y),hx,Ψ.persists p ans⟩
  obtain ⟨f,hf,e⟩ := Checks.search (R := fun _ => R) test total
  apply hk
  apply (Computable.snd.comp (hf.compute 0)).of_eq
  intro y
  exact of_not_not fun ne => bad ⟨_,(e 0 y).1,y,_,(e 0 y).2,ne⟩

theorem avoid (E : Condition) (Ψ : Functional) (hk : ¬ Computable K) :
    ∃ F : Condition, F.o = E.o ∧ E.Refines F ∧ F.Avoids Ψ K := by
  by_cases bad : ∃ x, E.src.Legal x ∧ ∃ y a, Ψ.eval (y,E.tree.node x) = some a ∧ a ≠ K y
  · obtain ⟨x,hx,y,a,ans,ne⟩ := bad
    exact ⟨E.restrict x hx 0,rfl,E.restrict_refines x hx 0,avoid_disagreement hx ans ne⟩
  exact ⟨E,rfl,E.refl,avoid_agreement hk bad⟩

end Condition

def requirements (K : RealSeq) (f : ℕ → Functional) : Requirement :=
  fun w E F => F.Avoids (f (w.length - 1)) K ∧ splittingReq f w E F

theorem requirements_ok {K : RealSeq} (hk : ¬ Computable K) (f : ℕ → Functional) :
    Admissible (requirements K f) := by
  intro w E fit
  obtain ⟨A,e,r,h⟩ := E.avoid (f (w.length - 1)) hk
  obtain ⟨B,b,t,l,g⟩ := splitting_ok f w A (fit.strengthen e r)
  exact ⟨B,b.trans e,r.trans t,lt_of_le_of_lt r.roots.length_le l,h.mono t,g⟩

open scoped Computability

namespace Trace
variable {R : Test} {req : Requirement} (H : Trace R req) {K : RealSeq}
  (inc : ∀ w E F, req w E F → requirements K FiniteUse.numbered w E F)
include inc

theorem avoids_index (n : ℕ) : ¬ (FiniteUse.numbered n).Computes H.g K := by
  have h := (inc _ _ _ (H.last_spec n).2.2.2.2.1).1
  have l : (H.state (H.last n)).stack.length = n+1 := by
    simpa [bits] using congrArg List.length (H.last_spec n).1
  have ef : H.final (n+1) = (H.state (H.last n+1)).current := by rw [final,time]
  rw [← ef,l,Nat.add_sub_cancel] at h
  exact h _ (H.final_branch _)

theorem captures_index (n : ℕ) {Y : RealSeq} (h : (FiniteUse.numbered n).Computes H.g Y) :
    ∃ x, H.induced x = degree Y := by
  obtain ⟨k,e⟩ := H.captured (f := FiniteUse.numbered) (fun w E F a => (inc w E F a).2) n h
  exact ⟨cell ⟨n+1,k⟩,e.symm⟩

theorem avoids_degree : ¬ degree K ≤ degree H.g := by
  intro le
  obtain ⟨n,h⟩ := FiniteUse.represents ((degree_le _ _).mp le)
  exact H.avoids_index inc n h

/-- Lemma 4.4(iv) for any run implementing the numbered requirements. -/
theorem lower_cone : Set.range H.induced = Set.Iic (degree H.g) := by
  apply Set.Subset.antisymm
  · rintro _ ⟨x,rfl⟩
    exact H.induced_le x
  · rintro ⟨d,Y,rfl⟩ le
    obtain ⟨n,h⟩ := FiniteUse.represents ((degree_le Y H.g).mp le)
    exact H.captures_index inc n h

end Trace

theorem avoidance_run (test : Node → ℕ → Bool) {K : RealSeq} (hk : ¬ Computable K) :
    ∃ (req : Requirement) (H : Trace (fun o n => test o n = true) req),
      ∀ Ψ : Functional, (¬ Ψ.Computes H.g K) ∧
        ∀ Y, Ψ.Computes H.g Y → ∃ x, H.induced x = degree Y := by
  let H := build test (requirements_ok hk FiniteUse.numbered)
  refine ⟨_,H,?_⟩
  intro Ψ
  obtain ⟨n,u⟩ := FiniteUse.covers Ψ
  exact ⟨fun h => H.avoids_index (K := K) (fun _ _ _ => id) n (u _ _ h),
    fun _ h => H.captures_index (K := K) (fun _ _ _ => id) n (u _ _ h)⟩

theorem range_below (test : Node → ℕ → Bool) {K : RealSeq} (hk : ¬ Computable K) :
    ∃ H : Trace (fun o n => test o n = true) (requirements K FiniteUse.numbered),
      ¬ degree K ≤ degree H.g ∧ Set.range H.induced = Set.Iic (degree H.g) := by
  let H := build test (requirements_ok hk FiniteUse.numbered)
  exact ⟨H,H.avoids_degree (K := K) (fun _ _ _ => id),H.lower_cone (K := K) (fun _ _ _ => id)⟩

end LIS.Guess
