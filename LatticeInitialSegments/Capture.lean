module
public import LatticeInitialSegments.Representation
public import LatticeInitialSegments.DegreeMap

/-! The splitting requirement (S) and the finite-functional form of Lemma 4.4(iv). -/
@[expose] public section
namespace LIS
open Encodable

/-- Extensional enumeration only. Deciding validity of a program is a separate issue. -/
theorem Functional.enumerate : ∃ f : ℕ → Functional, Function.Surjective f := by
  classical
  choose c hc using fun Ψ : Functional => index_exists Ψ.comp
  have inj : Function.Injective (fun Ψ => encode (c Ψ)) := by
    intro Ψ Φ eq
    have e : c Ψ = c Φ := encode_injective eq
    have ev : Ψ.eval = Φ.eval := by
      funext x
      have u := hc Ψ x
      rw [e,hc Φ x] at u
      exact encode_injective (Part.some_injective u.symm)
    cases Ψ
    cases Φ
    congr
  let _ : Nonempty Functional := ⟨⟨fun _ => none,Computable.const _,by simp,by simp⟩⟩
  exact ⟨_,(Function.leftInverse_invFun inj).surjective⟩

namespace Guess
namespace Condition

def Captures (E : Condition) (Ψ : Functional) :=
  ∀ X, E.src.Path X → ∀ Y, Ψ.Computes (E.tree.image X) Y →
    ∃ k : Stage E.o, degree Y = degree (project k X)

theorem Refines.image {E F : Condition} (h : E.Refines F) {X : RealSeq} (hx : F.src.Path X) :
    ∃ (p : E.o <+: F.o) (Q : Tree F.src E.src (Stage.transition p)),
      E.tree.image (Q.image X) = F.tree.image X := by
  obtain ⟨p,Q,e⟩ := h
  refine ⟨p,Q,?_⟩
  rw [← E.tree.comp_image Q hx]
  funext i
  simp only [Tree.image,e]
  rfl

theorem Captures.mono {E F : Condition} {Ψ : Functional} (h : E.Captures Ψ)
    (r : E.Refines F) : F.Captures Ψ := by
  intro X hx Y hy
  obtain ⟨p,Q,e⟩ := r.image hx
  rw [← e] at hy
  obtain ⟨k,hk⟩ := h _ (Q.image_path hx) _ hy
  exact ⟨Stage.move p k,hk.trans (degree_eq (Q.projection_equiv k hx))⟩

theorem capture (E : Condition) (Ψ : Functional) :
    ∃ F : Condition, F.o = E.o ∧ E.Refines F ∧ F.Captures Ψ := by
  obtain ⟨b,U,⟨x,d,hx,rfl,e⟩,out⟩ := proposition316 (P := table E.o) E.tree Ψ
  let A : Condition := ⟨E.o,_,U⟩
  have r : E.Refines A := ⟨List.prefix_refl _,((table E.o).restriction E.c x hx d).relabel _
    (fun a => (move_self (List.prefix_refl _) a).symm),e⟩
  rcases out with bad|⟨s,V,k,_,good⟩
  · exact ⟨A,rfl,r,fun X h Y g => (bad _ ⟨X,h,rfl⟩ Y g).elim⟩
  let B : Condition := ⟨E.o,s,U.comp V⟩
  have t : A.Refines B := ⟨List.prefix_refl _,V.relabel _
    (fun a => (move_self (List.prefix_refl _) a).symm),fun _ => rfl⟩
  refine ⟨B,rfl,r.trans t,?_⟩
  intro X h Y g
  obtain ⟨Z,hz,eq⟩ := good X h
  have yz : Y = Z := by
    funext y
    obtain ⟨_,f⟩ := g y
    exact Functional.unique hz f
  exact ⟨k,yz.symm ▸ degree_eq eq⟩

end Condition

def splittingReq (f : ℕ → Functional) : Requirement :=
  fun w _ F => F.Captures (f (w.length - 1))

theorem splitting_ok (f : ℕ → Functional) : Admissible (splittingReq f) := by
  intro w E _
  obtain ⟨A,e,r,h⟩ := E.capture (f (w.length - 1))
  obtain ⟨B,b,t,l⟩ := A.lengthen
  exact ⟨B,b.trans e,r.trans t,lt_of_le_of_lt r.roots.length_le l,h.mono t⟩

private theorem change_node {o v : Node} (e : o = v) (X Y : RealSeq)
    (h : ∃ k : Stage o, degree Y = degree (project k X)) :
    ∃ k : Stage v, degree Y = degree (project k X) := by
  subst v
  exact h

theorem Trace.captured {R : Test} {req : Requirement} (H : Trace R req) {f : ℕ → Functional}
    (inc : ∀ w E F, req w E F → splittingReq f w E F) (n : ℕ) {Y : RealSeq}
    (hy : (f n).Computes H.g Y) : ∃ k : Stage (path R (n+1)), degree Y = H.theta ⟨n+1,k⟩ := by
  have h := inc _ _ _ (H.last_spec n).2.2.2.2.1
  have l : (H.state (H.last n)).stack.length = n+1 := by
    simpa [bits] using congrArg List.length (H.last_spec n).1
  unfold splittingReq at h
  rw [l,Nat.add_sub_cancel] at h
  have ef : H.final (n+1) = (H.state (H.last n+1)).current := by rw [final,time]
  rw [← ef] at h
  rw [← H.image_G (n+1)] at hy
  exact change_node (H.final_node (n+1)) (H.G (n+1)) Y (h _ (H.path_G _) _ hy)

theorem splitting_run (test : Node → ℕ → Bool) :
    ∃ (req : Requirement) (H : Trace (fun o n => test o n = true) req),
      ∀ (Ψ : Functional) Y, Ψ.Computes H.g Y → ∃ x, H.induced x = degree Y := by
  let H := build test (splitting_ok FiniteUse.numbered)
  refine ⟨_,H,?_⟩
  intro Ψ Y hy
  obtain ⟨n,u⟩ := FiniteUse.covers Ψ
  obtain ⟨k,e⟩ := H.captured (f := FiniteUse.numbered) (fun _ _ _ => id) n (u _ _ hy)
  exact ⟨cell ⟨n+1,k⟩,e.symm⟩

end Guess
end LIS
