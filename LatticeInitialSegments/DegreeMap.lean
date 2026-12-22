module
public import LatticeInitialSegments.Fusion

/-! The map of Lemma 4.4 on the direct limit. Mathlib also allows partial
oracles, so restrict the ambient order to degrees with total representatives. -/
@[expose] public section
namespace LIS
open scoped Computability

abbrev TotalDegree := Set.range (fun X : RealSeq => toAntisymmetrization TuringReducible (oracle X))

def degree (X : RealSeq) : TotalDegree :=
  ⟨toAntisymmetrization TuringReducible (oracle X), X, rfl⟩

theorem degree_le (X Y : RealSeq) : degree X ≤ degree Y ↔ oracle X ≤ᵀ oracle Y := Iff.rfl

theorem degree_eq {X Y : RealSeq} (h : oracle X ≡ᵀ oracle Y) : degree X = degree Y :=
  le_antisymm ((degree_le _ _).mpr h.1) ((degree_le _ _).mpr h.2)

namespace Guess

noncomputable def project {o : Node} (k : Stage o) (X : RealSeq) :=
  (table o).unionTable.proj k X

private theorem along {o v a b : Node} (e : o = a) (f : v = b) (p : o <+: v) (q : a <+: b)
    (X Y : RealSeq) (h : ∀ k : Stage o, degree (project k X) = degree (project (Stage.move p k) Y)) :
    ∀ k : Stage a, degree (project k X) = degree (project (Stage.move q k) Y) := by
  subst a b
  exact h

namespace Trace
variable {R : Test} {req : Requirement} (H : Trace R req)

noncomputable def theta (x : Point R) := degree (project x.2 (H.G x.1))

theorem theta_move {i j : ℕ} (le : i ≤ j) (k : Stage (path R i)) :
    H.theta ⟨i,k⟩ = H.theta ⟨j,Stage.move (path_prefix R le) k⟩ := by
  obtain ⟨p,Q,e⟩ := H.factor_G le
  apply along (H.final_node i) (H.final_node j) p (path_prefix R le) (H.G i) (H.G j) _ k
  intro a
  rw [← e]
  exact degree_eq (Q.projection_equiv a (H.path_G j))

theorem theta_mono : Monotone H.theta := by
  rintro ⟨i,x⟩ ⟨j,y⟩ ⟨m,a,b,h⟩
  rw [H.theta_move a x,H.theta_move b y]
  exact (degree_le _ _).mpr ((table (path R m)).projection_mono h (H.G m))

noncomputable def induced : Limit R →o TotalDegree where
  toFun := Quotient.lift H.theta (fun _ _ h => le_antisymm (H.theta_mono h.1) (H.theta_mono h.2))
  monotone' := fun x y => Quotient.inductionOn₂ x y (fun _ _ h => H.theta_mono h)

theorem induced_cell (x : Point R) : H.induced (cell x) = H.theta x := rfl

theorem theta_top (i : ℕ) : H.theta ⟨i,⊤⟩ = degree H.g := by
  have e : project (⊤ : Stage (path R i)) (H.G i) = H.G i :=
    funext fun _ => (table _).unionTable.rep_top _
  change degree (project _ _) = _
  rw [e,← H.image_G i]
  exact (degree_eq ((H.final i).tree.image_equiv (H.path_G i))).symm

theorem theta_bot (i : ℕ) : H.theta ⟨i,⊥⟩ = degree (fun _ => 0) :=
  congrArg degree (funext fun _ => (table (path R i)).unionTable.rep_bot _)

theorem induced_le (x : Limit R) : H.induced x ≤ degree H.g := by
  induction x using Quotient.inductionOn with
  | _ a =>
    rw [← H.theta_top a.1]
    exact (degree_le _ _).mpr ((table (path R a.1)).projection_mono
      (show a.2 ≤ ⊤ from le_top) (H.G a.1))

end Trace
end Guess
end LIS
