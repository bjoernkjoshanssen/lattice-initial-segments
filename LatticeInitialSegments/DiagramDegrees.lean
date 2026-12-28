module
public import LatticeInitialSegments.DiagramFusion
public import LatticeInitialSegments.DiagramTraversal
public import LatticeInitialSegments.DegreeJoin
public import LatticeInitialSegments.Join

/-! The projection map on the limit of the diagram. This construction
applies also when the work between switches includes growing frames,
provided the trace and factor invariants have been verified. -/
@[expose] public section
namespace LIS.Full.Diagram
open Guess Machine
set_option synthInstance.maxSize 2048

variable {p : Policy} {hp : Computable₂ p} {R : Test} {T : Trace R hp}
  {L : Type} [SemilatticeSup L]

namespace Paths
variable (P : Paths T)

noncomputable def theta (x : Point R) := degree (Guess.project x.2 (P.source x.1))

theorem theta_step (n : ℕ) (k : Stage (path R n)) :
    P.theta ⟨n,k⟩ = P.theta ⟨n+1,Stage.move (path_prefix R (Nat.le_succ n)) k⟩ := by
  obtain ⟨Q,h⟩ := P.step n
  change degree (Guess.project k (P.source n)) = _
  rw [← h]
  exact degree_eq (Q.projection_equiv k (P.legal _))

theorem theta_move {i j : ℕ} (le : i ≤ j) (k : Stage (path R i)) :
    P.theta ⟨i,k⟩ = P.theta ⟨j,Stage.move (path_prefix R le) k⟩ := by
  induction j,le using Nat.le_induction with
  | base => rw [Condition.move_self]
  | succ j le ih => rw [ih,P.theta_step j,Stage.move_trans]

theorem monotone : Monotone P.theta := by
  rintro ⟨i,x⟩ ⟨j,y⟩ ⟨m,a,b,h⟩
  rw [P.theta_move a x,P.theta_move b y]
  exact (degree_le _ _).mpr ((table (path R m)).projection_mono h (P.source m))

noncomputable def induced : Limit R →o TotalDegree where
  toFun := Quotient.lift P.theta (fun _ _ h => le_antisymm (P.monotone h.1) (P.monotone h.2))
  monotone' := fun x y => Quotient.inductionOn₂ x y (fun _ _ h => P.monotone h)

noncomputable def interpret (iso : Limit R ≃o L) : L →o TotalDegree :=
  P.induced.comp iso.symm.toOrderHom

variable (iso : Limit R ≃o L)

theorem projection (n : ℕ) (k : Stage (path R n)) :
    P.interpret iso (iso (cell ⟨n,k⟩)) = degree (Guess.project k (P.source n)) := by
  change P.induced (iso.symm (iso _)) = _
  rw [iso.symm_apply_apply]
  rfl

private theorem move_cell {i j : ℕ} (h : i ≤ j) (k : Stage (path R i)) :
    cell (R := R) ⟨i,k⟩ = cell ⟨j,Stage.move (path_prefix R h) k⟩ := by
  have eq := Condition.move_self (path_prefix R (le_refl j)) (Stage.move (path_prefix R h) k)
  exact Quotient.sound ⟨⟨j,h,le_rfl,eq.ge⟩,⟨j,le_rfl,h,eq.le⟩⟩

private theorem at_stage (a : L) :
    ∃ n, ∃ k : Stage (path R n), a = iso (cell ⟨n,k⟩) := by
  obtain ⟨x,rfl⟩ := iso.surjective a
  induction x using Quotient.inductionOn with
  | _ x => exact ⟨x.1,x.2,rfl⟩

private theorem common (a b : L) :
    ∃ n, ∃ k l : Stage (path R n), a = iso (cell ⟨n,k⟩) ∧ b = iso (cell ⟨n,l⟩) := by
  obtain ⟨i,k,rfl⟩ := at_stage iso a
  obtain ⟨j,l,rfl⟩ := at_stage iso b
  exact ⟨max i j,_,_,congrArg iso (move_cell (le_max_left i j) k),
    congrArg iso (move_cell (le_max_right i j) l)⟩

private theorem same_stage {n : ℕ} {k l : Stage (path R n)} (le : k ≤ l) :
    iso (cell ⟨n,k⟩) ≤ iso (cell ⟨n,l⟩) :=
  iso.monotone (show Eventually (R := R) ⟨n,k⟩ ⟨n,l⟩ from
    ⟨n,le_rfl,le_rfl,by simpa only [Condition.move_self]⟩)

theorem join (a b : L) :
    P.interpret iso (a ⊔ b) = P.interpret iso a ⊔ P.interpret iso b := by
  refine le_antisymm ?_ (sup_le ((P.interpret iso).monotone le_sup_left)
    ((P.interpret iso).monotone le_sup_right))
  obtain ⟨n,k,l,rfl,rfl⟩ := common iso a b
  have upper := sup_le (same_stage iso (show k ≤ k ⊔ l from le_sup_left))
    (same_stage iso (show l ≤ k ⊔ l from le_sup_right))
  refine ((P.interpret iso).monotone upper).trans (le_of_eq ?_)
  rw [P.projection,P.projection,P.projection]
  exact (degree_eq ((table _).projection_join k l (P.source n))).trans (degree_combine _ _)

theorem bottom [BoundedOrder L] : P.interpret iso ⊥ = ⊥ := by
  refine le_antisymm (((P.interpret iso).monotone (bot_le (a :=
    iso (cell ⟨0,⊥⟩)))).trans (le_of_eq ?_)) bot_le
  rw [P.projection]
  exact congrArg degree (show Guess.project (⊥ : Stage (path R 0)) (P.source 0) = Post.zero from
    funext fun _ => (table _).unionTable.rep_bot _)

theorem at_top (n : ℕ) :
    P.interpret iso (iso (cell ⟨n,⊤⟩)) = degree P.G := by
  rw [P.projection,show Guess.project (⊤ : Stage (path R n)) (P.source n) = P.source n from
    funext fun _ => (table _).unionTable.rep_top _,← P.image n]
  exact (degree_eq ((P.tree n).image_equiv (P.legal n))).symm

theorem top [BoundedOrder L] : P.interpret iso ⊤ = degree P.G := by
  refine le_antisymm ?_ ((P.at_top iso 0).ge.trans ((P.interpret iso).monotone le_top))
  obtain ⟨n,k,eq⟩ := at_stage iso ⊤
  rw [eq,← P.at_top iso n]
  exact (P.interpret iso).monotone (same_stage iso le_top)

end Paths

/-- End-to-end test with genuine changing lattices and real-stage growth.
The resulting map need not separate elements or exhaust the interval. -/
theorem Pilot.projections [BoundedOrder L] [Nontrivial L] (S : SigmaThreePresentable (degree Post.zero) L) :
    ∃ (R : Test) (iso : Limit R ≃o L) (p : Policy) (hp : Computable₂ p)
      (T : Trace R hp) (P : Paths T) (f : L →o TotalDegree),
      (∀ n (k : Stage (path R n)), f (iso (cell ⟨n,k⟩)) = degree (Guess.project k (P.source n))) ∧
      f ⊥ = ⊥ ∧ f ⊤ = degree P.G ∧ degree P.G ≤ Post.degreeJump ⊥ ∧
      ∀ a b, f (a ⊔ b) = f a ⊔ f b := by
  obtain ⟨R,p,hp,T,gen,⟨iso⟩,_,compiler,chain⟩ := Pilot.of_sigmaThree S
  obtain ⟨P⟩ := T.fuse (fun s => (chain s).joined compiler _)
  refine ⟨R,iso,p,hp,T,P,P.interpret iso,P.projection iso,P.bottom iso,P.top iso,?_,P.join iso⟩
  change degree P.G ≤ Post.degreeJump (degree Post.zero)
  rw [Post.degreeJump_degree]
  exact P.bound

end LIS.Full.Diagram
