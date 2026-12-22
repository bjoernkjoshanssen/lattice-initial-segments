module
public import LatticeInitialSegments.Requests

/-! Lemma 4.4(iii) and the isomorphism onto the full initial segment. -/
@[expose] public section
namespace LIS.Guess.Trace

private theorem project_at {o v : Node} (e : o = v) {x : Word} (h : Small o x)
    (g : Small v x) (X : RealSeq) :
    project (Stage.ofWord o x h) X = project (Stage.ofWord v x g) X := by
  subst v
  rfl

variable {R : Test} {req : Requirement} (H : Trace R req) {s : ℕ →. ℕ}
  (diag : ∀ w E F, req w E F → diagonalReq s w E F)
include diag

theorem diagonal_at {i : ℕ} (a b : Stage (path R i)) (e : ℕ)
    (h : (FiniteUse.numbered e).Computes (project b (H.G i)) (project a (H.G i))) :
    Eventually (R := R) ⟨i,a⟩ ⟨i,b⟩ := by
  obtain ⟨n,l,q⟩ := request_at i e a.rep b.rep
  obtain ⟨v,j,p,len⟩ := H.final_saved l
  have d := diag _ _ _ (H.last_spec n).2.2.2.2.1
  unfold diagonalReq at d
  rw [H.last_length,Nat.add_sub_cancel,q] at d
  have u : (H.state (H.last n)).current.o = path R (n+1) :=
    (H.state _).fits.node.trans (H.last_spec n).1
  have hx : Small (H.final i).o a.rep := by rw [H.final_node]; exact a.small
  have hy : Small (H.final i).o b.rep := by rw [H.final_node]; exact b.small
  apply (eventually_iff _ _).mpr
  refine ⟨n+1,Nat.le_succ_of_le l,Nat.le_succ_of_le l,?_⟩
  change Below (path R (n+1)) a.rep b.rep
  by_contra bad
  have r := d v j (H.final i) p len hx hy (by rw [u]; exact bad)
  have branch : (H.state (H.last n+1)).current.tree.Branch
      ((H.final i).tree.image (H.G i)) := by
    rw [H.image_G]
    exact H.final_branch (n+1)
  apply r.blocks _ (H.path_G i) branch
  change (FiniteUse.numbered e).Computes
    (project (Stage.ofWord _ b.rep hy) (H.G i)) (project (Stage.ofWord _ a.rep hx) (H.G i))
  rw [project_at (H.final_node i) hy b.small,project_at (H.final_node i) hx a.small,
    Stage.of_rep,Stage.of_rep]
  exact h

theorem theta_reflect {x y : Point R} (h : H.theta x ≤ H.theta y) : x ≤ y := by
  obtain ⟨i,a⟩ := x
  obtain ⟨j,b⟩ := y
  have l := le_max_left i j
  have r := le_max_right i j
  rw [H.theta_move l,H.theta_move r] at h
  let u := Stage.move (path_prefix R l) a
  let v := Stage.move (path_prefix R r) b
  have t : degree (project u (H.G (max i j))) ≤ degree (project v (H.G (max i j))) := h
  obtain ⟨e,g⟩ := FiniteUse.represents ((degree_le _ _).mp t)
  obtain ⟨k,m,n,z⟩ := H.diagonal_at diag u v e g
  refine ⟨k,l.trans m,r.trans n,?_⟩
  change Stage.move (path_prefix R m) (Stage.move (path_prefix R l) a) ≤
    Stage.move (path_prefix R n) (Stage.move (path_prefix R r) b) at z
  rw [Stage.move_trans,Stage.move_trans] at z
  exact z

theorem induced_reflect {x y : Limit R} (h : H.induced x ≤ H.induced y) : x ≤ y := by
  induction x,y using Quotient.inductionOn₂ with
  | _ a b => exact H.theta_reflect diag (x := a) (y := b) h


noncomputable def segment
    (d : ∀ w E F, req w E F → diagonalReq s w E F)
    (p : ∀ w E F, req w E F → requirements halts FiniteUse.numbered w E F) :
    Limit R ≃o Set.Iic (degree H.g) := by
  let f : Limit R → Set.Iic (degree H.g) := fun x => ⟨H.induced x,H.induced_le x⟩
  have inj : Function.Injective f := by
    intro x y eq
    have e : H.induced x = H.induced y := congrArg Subtype.val eq
    exact le_antisymm (H.induced_reflect d e.le) (H.induced_reflect d e.ge)
  have surj : Function.Surjective f := by
    rintro ⟨b,hb⟩
    obtain ⟨x,e⟩ := (show b ∈ Set.range H.induced by rw [H.lower_cone p]; exact hb)
    exact ⟨x,Subtype.ext e⟩
  exact ⟨Equiv.ofBijective f ⟨inj,surj⟩,fun {_ _} =>
    ⟨H.induced_reflect d,fun h => H.induced.monotone h⟩⟩

end LIS.Guess.Trace
