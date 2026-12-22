module
public import LatticeInitialSegments.BlockRecursion

/-! Definition 3.13 and Lemma 3.15. The splitting conditions are stated
on the composite tree so they can be used independently of its construction. -/
@[expose] public section
namespace LIS
variable {L M : Type} [Lattice L] [BoundedOrder L] [Lattice M] [BoundedOrder M]

structure Tree.Splitting {S : Space L} {D : Space M} {φ : Map M L}
    (T : Tree S D φ) (Ψ : Functional) (k : L) : Prop where
  converges : ∀ {n x}, x ∈ S.level n → ∀ y < n, Ψ.eval (y,T.node x) ≠ none
  agrees : ∀ {n x v}, x ∈ S.level n → v ∈ S.level n →
    S.tab.project k x = S.tab.project k v → ¬ T.Conflict Ψ x v
  separates : ∀ {n x v}, x ∈ S.level n → v ∈ S.level n →
    S.tab.project k x ≠ S.tab.project k v → T.Conflict Ψ x v

theorem Table.project_append_iff (U : Table L ℕ) (k : L) {x y : Word}
    (h : x.length = y.length) (a b : Word) :
    U.project k (x ++ a) = U.project k (y ++ b) ↔
      U.project k x = U.project k y ∧ U.project k a = U.project k b := by
  simp only [Table.project,List.map_append]
  exact ⟨fun e => List.append_inj e (by simpa using h),fun ⟨e,f⟩ => by rw [e,f]⟩

namespace Plan
variable [Finite L] [Nontrivial L] {d : ℕ} {P : Code.Presentation L d} {c : Schedule}
  {D : Space M} {φ : Map M L} [Primcodable L] [Inhabited L]
  (i : Plan P c D φ)
local notation "πₗ" => P.unionTable.project

theorem transfer (k : L) {n : ℕ} {x y : Word} (hx : x ∈ i.domain.level n)
    (hy : y ∈ i.domain.level n) :
    πₗ k (i.node x) = πₗ k (i.node y) ↔ πₗ k x = πₗ k y := by
  induction n generalizing x y with
  | zero =>
    have : x = y := (List.length_eq_zero_iff.mp (i.domain.length_of_mem hx)).trans
      (List.length_eq_zero_iff.mp (i.domain.length_of_mem hy)).symm
    simp [this]
  | succ n ih =>
    obtain ⟨u,hu,a,ha,rfl⟩ := i.domain.parent hx
    obtain ⟨v,hv,b,hb,rfl⟩ := i.domain.parent hy
    have l := i.domain.length_of_mem hu
    have r := i.domain.length_of_mem hv
    have e := (i.level hu).2.trans (i.level hv).2.symm
    rw [node_snoc,node_snoc,l,r,P.unionTable.project_append_iff _ e,
      P.unionTable.project_append_iff _ (l.trans r.symm),ih hu hv,
      (i.valid n).2.2.2.1 a (List.mem_range.mpr ha) b (List.mem_range.mpr hb) k]
    simp [Table.project,Table.rep_eq]

theorem reflects {m n : ℕ} {x y : Word} (hx : x ∈ i.domain.level m)
    (hy : y ∈ i.domain.level n) (h : i.node x <+: i.node y) : x <+: y := by
  have le := h.length_le
  rw [(i.level hx).2,(i.level hy).2] at le
  obtain ⟨v,hv,e⟩ := i.domain.ancestor hy (i.strict.le_iff_le.mp le)
  have eq := List.prefix_iff_eq_take.mp h
  rw [(i.level hx).2,← (i.level hv).2,← List.prefix_iff_eq_take.mp (i.node_prefix e)] at eq
  have g := (i.transfer ⊤ hx hv).mp (congrArg (πₗ ⊤) eq)
  have : x = v := by
    simpa [Table.project,show P.unionTable.rep ⊤ = id from funext P.unionTable.rep_top] using g
  exact this.symm ▸ e

noncomputable def splittingTree : Tree i.domain i.src (Map.ident L) where
  node := i.node
  computable := node_program.compute i
  legal := fun h => i.src.legal_of_mem (i.level h).1
  order := fun h g => ⟨i.reflects h g,i.node_prefix⟩
  lengths := fun h g => (i.level h).2.trans (i.level g).2.symm
  transfer := fun j {_ _ _} h g => i.transfer j h g

noncomputable def composite : Tree i.domain D φ := i.tree.comp i.splittingTree

theorem separates {n : ℕ} {x y : Word} (hx : x ∈ i.domain.level n) (hy : y ∈ i.domain.level n)
    (ne : πₗ i.k x ≠ πₗ i.k y) : i.tree.Conflict i.Ψ (i.node x) (i.node y) := by
  induction n generalizing x y with
  | zero =>
    rw [List.length_eq_zero_iff.mp (i.domain.length_of_mem hx),
      List.length_eq_zero_iff.mp (i.domain.length_of_mem hy)] at ne
    exact (ne rfl).elim
  | succ n ih =>
    obtain ⟨u,hu,a,ha,rfl⟩ := i.domain.parent hx
    obtain ⟨v,hv,b,hb,rfl⟩ := i.domain.parent hy
    by_cases eq : πₗ i.k u = πₗ i.k v
    · have diff : ¬ P.unionTable.rel i.k a b := by
        intro g
        exact ne ((P.unionTable.project_append_iff i.k
          ((i.domain.length_of_mem hu).trans (i.domain.length_of_mem hv).symm) _ _).mpr
          ⟨eq,by simpa [Table.project,Table.rep_eq] using g⟩)
      rw [node_snoc,node_snoc,i.domain.length_of_mem hu,i.domain.length_of_mem hv]
      exact (i.valid n).2.2.2.2 _ (i.level hu).1 _ (i.level hv).1 a (List.mem_range.mpr ha)
        b (List.mem_range.mpr hb) diff
    · exact Tree.conflict_mono (ih hu hv eq) (i.splittingTree.legal hu) (i.splittingTree.legal hv)
        (i.splittingTree.legal hx) (i.splittingTree.legal hy)
        (i.node_prefix (List.prefix_append _ _)) (i.node_prefix (List.prefix_append _ _))

theorem lemma315 : i.composite.Splitting i.Ψ i.k := by
  constructor
  · intro n x hx y hy
    cases n with
    | zero => omega
    | succ n =>
      obtain ⟨u,hu,a,ha,rfl⟩ := i.domain.parent hx
      change i.Ψ.eval (y,i.tree.node (i.node (u ++ [a]))) ≠ none
      rw [node_snoc,i.domain.length_of_mem hu]
      exact ((i.valid n).2.2.1 _ (i.level hu).1 a (List.mem_range.mpr ha)).2 y
        (List.mem_range.mpr hy)
  · rintro n x v hx hv e ⟨y,a,b,ne⟩
    exact (i.least i.k).mpr le_rfl (i.node x,i.node v,y)
      ⟨i.splittingTree.legal hx,i.splittingTree.legal hv,(i.transfer i.k hx hv).mpr e,a,b,ne⟩
  · exact fun hx hv e => i.separates hx hv e

/-- The construction needs no additional oracle after the plan is fixed. -/
theorem programs :
    ∃ code : ((Program × Program) × Cut × L) → Program × Program × Program, Primrec code ∧
      ∀ i : Plan P c D φ, Index (code i.desc).1 i.schedule.stage ∧
        Index (code i.desc).2.1 i.splittingTree.node ∧ Index (code i.desc).2.2 i.composite.node := by
  obtain ⟨a,ha,ea⟩ := (schedule_uniform (P := P) (c := c) (D := D) (φ := φ)).compile
  obtain ⟨b,hb,eb⟩ := (node_program (P := P) (c := c) (D := D) (φ := φ)).compile
  obtain ⟨g,hg,eg⟩ := ((node_uniform (P := P) (c := c) (D := D) (φ := φ)).comp node_program).compile
  exact ⟨_,ha.pair (hb.pair hg),fun i => ⟨ea i,eb i,eg i⟩⟩

end Plan
end LIS
