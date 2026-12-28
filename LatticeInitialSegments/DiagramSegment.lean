module
public import LatticeInitialSegments.DiagramDegrees
public import LatticeInitialSegments.StackCapture

/-! What remains to be verified of a full requirements policy. The
growth-only policy need not satisfy these hypotheses. In particular a
temporary failure of an inequality at a finite level is insufficient
for diagonalization, since a later map can identify the two labels. -/
@[expose] public section
namespace LIS.Full.Diagram.Paths
open Guess Machine
set_option synthInstance.maxSize 2048

variable {p : Policy} {hp : Computable₂ p} {R : Test} {T : Trace R hp} (P : Paths T)
  {n : ℕ} {r : Route} {i : ℕ} {k : Stage (path R n)} {src : Query.Source}

/-- A surviving splitting attempt may sit strictly inside the saved
route at this depth. A partial factor to that route suffices to identify
its captured degree with the projection in the direct limit. -/
theorem capture
    (secured : Secured (table (path R n)) hp r src i k)
    (base : (Switch.space (path R n)).Legal src.2)
    {φ : Map (Stage []) (Stage (path R n))}
    (laws : ((publication hp).parent r).Laws (Switch.space (path R n)) (Switch.space []) φ)
    (good : ∀ t, Good (table (path R n)) ((publication hp).rows i t))
    {t₀ : ℕ} (root : 0 < ((publication hp).rows i t₀).length)
    (ns : Respects (table (path R n)) (read ((publication hp).rows i t₀) []) k
      (Dialogue.evidence src ((publication hp).parent r).rows))
    (factor : Factors (publication hp) (path R n) (path R n) r (T.survivor n))
    {Y : RealSeq} (computes : (FiniteUse.numbered src.1).Computes P.G Y) :
    degree Y = P.theta ⟨n,k⟩ := by
  obtain ⟨U,F,Z,reads,_,hz,img,cap⟩ := secured.capture P.follows base laws good root ns
  obtain ⟨surv,_,saved⟩ := T.survives n
  obtain ⟨Q,eq⟩ := factor.recover (List.prefix_refl _) (surv.growth.unbounded saved)
    reads (P.reads n)
  let C := cone (table (path R n)) src.2 base
  have same : C.image (F.image Z) = Q.image (P.source n) := by
    apply U.image_inj (C.image_path (F.image_path hz)) (Q.image_path (P.legal n))
    rw [← U.comp_image C (F.image_path hz),eq _ (P.legal n),P.image]
    exact img
  have a : degree (Guess.project k (C.image (F.image Z))) = degree Y :=
    (degree_eq (C.projection_equiv k (F.image_path hz))).trans (degree_eq (cap _ computes)).symm
  rw [same] at a
  have b := degree_eq (Q.projection_equiv k (P.legal n))
  change degree (Guess.project k (Q.image (P.source n))) =
    degree (Guess.project (Stage.move (List.prefix_refl _) k) (P.source n)) at b
  rw [Condition.move_self] at b
  exact a.symm.trans b

/-- D. Any numbered reduction between projections at a common depth
must be witnessed by the order at some later finite stage. -/
def Diagonal := ∀ n (a b : Stage (path R n)) e,
  (FiniteUse.numbered e).Computes (Guess.project b (P.source n)) (Guess.project a (P.source n)) →
    Eventually (R := R) ⟨n,a⟩ ⟨n,b⟩

/-- S. Only total outputs on the constructed real require a label. -/
def Splitting := ∀ e Y, (FiniteUse.numbered e).Computes P.G Y →
  ∃ n, ∃ k : Stage (path R n), degree Y = P.theta ⟨n,k⟩

/-- N. The first jump is avoided. -/
def Avoidance := ∀ e, ¬ (FiniteUse.numbered e).Computes P.G (Post.jump Post.zero)

variable {L : Type} [SemilatticeSup L] [BoundedOrder L] (iso : Limit R ≃o L)

omit [BoundedOrder L] in
theorem reflects (d : P.Diagonal) {a b : L} (h : P.interpret iso a ≤ P.interpret iso b) :
    a ≤ b := by
  obtain ⟨n,k,l,rfl,rfl⟩ := common iso a b
  rw [P.projection,P.projection] at h
  obtain ⟨e,comp⟩ := FiniteUse.represents ((degree_le _ _).mp h)
  exact iso.monotone (d n k l e comp)

include iso in
theorem initialSegment (d : P.Diagonal) (s : P.Splitting) (avoid : P.Avoidance) :
    degree P.G < Post.degreeJump ⊥ ∧ Nonempty (L ≃o Set.Iic (degree P.G)) := by
  constructor
  · change degree P.G < Post.degreeJump (degree Post.zero)
    rw [Post.degreeJump_degree]
    refine lt_of_le_not_ge P.bound (fun ge => ?_)
    obtain ⟨e,comp⟩ := FiniteUse.represents ((degree_le _ _).mp ge)
    exact avoid e comp
  · let f : L → Set.Iic (degree P.G) := fun a =>
      ⟨P.interpret iso a,((P.interpret iso).monotone le_top).trans (P.top iso).le⟩
    have inj : Function.Injective f := by
      intro x y eq
      have h : P.interpret iso x = P.interpret iso y := congrArg Subtype.val eq
      exact le_antisymm (P.reflects iso d h.le) (P.reflects iso d h.ge)
    have onto : Function.Surjective f := by
      rintro ⟨y,le⟩
      obtain ⟨Y,rfl⟩ := Post.representative y
      obtain ⟨e,comp⟩ := FiniteUse.represents ((degree_le Y P.G).mp le)
      obtain ⟨n,k,h⟩ := s e Y comp
      exact ⟨iso (cell ⟨n,k⟩),Subtype.ext ((P.projection iso n k).trans h.symm)⟩
    exact ⟨⟨Equiv.ofBijective f ⟨inj,onto⟩,fun {_ _} =>
      ⟨P.reflects iso d,fun h => (P.interpret iso).monotone h⟩⟩⟩

end LIS.Full.Diagram.Paths
