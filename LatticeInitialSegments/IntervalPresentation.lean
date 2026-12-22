module
public import LatticeInitialSegments.IntervalNames

/-! Lemma 2.31. By Definition 2.30 a Σ₃(b) presentation is a
Σ₂(b′) presentation, hence uses a b″-c.e. preorder and b″-recursive join. -/
@[expose] public section
namespace LIS
open Post Guess

abbrev SigmaThreePresentable (b : TotalDegree) (L : Type) [SemilatticeSup L] [BoundedOrder L] :=
  SigmaTwoPresentable (degreeJump b) L

variable {L M : Type} [SemilatticeSup L] [BoundedOrder L] [SemilatticeSup M] [BoundedOrder M]

theorem SigmaTwoPresentable.map {x : TotalDegree} (h : SigmaTwoPresentable x L)
    (e : L ≃o M) : SigmaTwoPresentable x M := by
  obtain ⟨X,rfl,⟨S⟩⟩ := h
  refine ⟨X,rfl,⟨⟨e ∘ S.val,e.surjective.comp S.onto,S.join,?_,?_,S.join_rec⟩⟩⟩
  · intro i j
    simp only [Function.comp_apply,S.join_spec,e.map_sup]
  · have eq : nameOrder (e ∘ S.val) = nameOrder S.val := by
      funext i
      exact propext e.le_iff_le
    rw [eq]
    exact S.order_ce

/-- Lemma 2.31, including the degenerate interval. -/
theorem interval_sigmaThree {a b : TotalDegree} (h : a ≤ b) :
    letI : Fact (a ≤ b) := ⟨h⟩
    SigmaThreePresentable b (Set.Icc a b) := by
  obtain ⟨B,rfl⟩ := representative b
  let : Fact (a ≤ degree B) := ⟨h⟩
  obtain ⟨N⟩ := Interval.names h
  obtain ⟨j,r,s⟩ := N.joins
  exact ⟨jump B,(degreeJump_degree B).symm,⟨⟨N.val,N.onto,j,s,N.order,r⟩⟩⟩

theorem initial_segment_sigmaThree (b : TotalDegree) :
    SigmaThreePresentable b (Set.Iic b) := by
  let : Fact (⊥ ≤ b) := ⟨bot_le⟩
  exact SigmaTwoPresentable.map (interval_sigmaThree (bot_le : ⊥ ≤ b))
    (Set.orderIsoOfEq _ _ Set.Icc_bot)

theorem cone_le {x : TotalDegree} (u : Set.Iic x) (v : Set.Iic u.val) : v.val ≤ x :=
  le_trans (show v.val ≤ u.val from v.property) (show u.val ≤ x from u.property)

/-- Restrict an isomorphism of lower cones to a smaller cone.
No infimum operation on degrees is required. -/
def restrictCone {x y : TotalDegree} (e : Set.Iic x ≃o Set.Iic y) (u : Set.Iic x) :
    Set.Iic u.val ≃o Set.Iic (e u).val where
  toFun v := ⟨(e ⟨v.val,cone_le u v⟩).val,
    e.monotone (show (⟨v.val,cone_le u v⟩ : Set.Iic x) ≤ u from v.property)⟩
  invFun v := ⟨(e.symm ⟨v.val,cone_le (e u) v⟩).val,by
    have l := e.symm.monotone
      (show (⟨v.val,cone_le (e u) v⟩ : Set.Iic y) ≤ e u from v.property)
    rw [e.symm_apply_apply] at l
    exact l⟩
  left_inv v := Subtype.ext (congrArg (fun i : Set.Iic x => i.val)
    (e.symm_apply_apply ⟨v.val,cone_le u v⟩))
  right_inv v := Subtype.ext (congrArg (fun i : Set.Iic y => i.val)
    (e.apply_symm_apply ⟨v.val,cone_le (e u) v⟩))
  map_rel_iff' := fun {v w} => @OrderIso.le_iff_le _ _ _ _ e
    ⟨v.val,cone_le u v⟩ ⟨w.val,cone_le u w⟩

/-- A necessary condition for two lower cones to be isomorphic.
Each Σ₂(x) type has a Σ₃(h) presentation at some strictly smaller h than y. -/
theorem presentation_of_cone_iso {x y : TotalDegree}
    (low : degreeJump (degreeJump (degree zero)) ≤ x)
    (e : Set.Iic x ≃o Set.Iic y) (S : SigmaTwoPresentable x L) :
    ∃ h < y, SigmaThreePresentable h L := by
  obtain ⟨g,l,⟨f⟩⟩ := lattice_initial_segments low S
  let u : Set.Iic x := ⟨g,l.le⟩
  have t : e u < ⊤ := by
    rw [← e.map_top,e.lt_iff_lt]
    exact l
  exact ⟨(e u).val,t,(initial_segment_sigmaThree (e u).val).map
    (f.trans (restrictCone e u)).symm⟩

end LIS
