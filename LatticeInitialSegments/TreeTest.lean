module
public import LatticeInitialSegments.StageChecks

/-! Deciding the finite tree laws uniformly in the diagram node.
The test ranges over the actual finite levels, even for an arbitrary
input list of rows. The transfer test ranges over the whole lattice. -/
@[expose] public section
namespace LIS.Full.Splitting
open Guess

private def laws (o : Node) (l : List Rows) :=
  ∀ m ∈ List.range l.length, ∀ x ∈ (Switch.space o).level m,
    (Switch.space o).Legal (read l x) ∧
    (∀ n ∈ List.range l.length, ∀ y ∈ (Switch.space o).level n,
      (read l x <+: read l y ↔ x <+: y)) ∧
    (∀ y ∈ (Switch.space o).level m,
      (read l x).length = (read l y).length ∧
      ∀ k, ((table o).unionTable.project k (read l x) =
        (table o).unionTable.project k (read l y) ↔
        (table o).unionTable.project k x = (table o).unionTable.project k y))

private theorem laws_iff (o : Node) (l : List Rows) : laws o l ↔ Good (table o) l := by
  simp only [laws,List.mem_range]
  constructor
  · intro h
    exact ⟨fun _ _ b hx => (h _ b _ hx).1,
      fun _ _ _ _ b c hx hy => (h _ b _ hx).2.1 _ c _ hy,
      fun _ _ _ b hx hy => ((h _ b _ hx).2.2 _ hy).1,
      fun k _ _ _ b hx hy => ((h _ b _ hx).2.2 _ hy).2 k⟩
  · intro h m b x hx
    exact ⟨h.legal b hx,fun _ c _ hy => h.order b c hx hy,
      fun _ hy => ⟨h.lengths b hx hy,fun k => h.transfer k b hx hy⟩⟩

private theorem prefixTest {A : Type} [Primcodable A] {x y : Node → A → Word}
    (hx : Uniform id x) (hy : Uniform id y) :
    Checks id (fun o a => x o a <+: y o a) := by
  simp only [List.prefix_iff_eq_take]
  exact Checks.eq hx (Uniform.apply₂ Primrec.list_take.to_comp
    (Uniform.apply₁ Computable.list_length hx) hy)

theorem good_check : Checks (@id Node) (fun o => Good (table o)) := by
  have eq : laws = fun o => Good (table o) := by
    funext o l
    exact propext (laws_iff o l)
  rw [← eq]
  unfold laws Space.Legal
  with_reducible repeat' first
    | exact Uniform.input
    | apply Uniform.left
    | apply Uniform.right
    | apply Checks.conj
    | apply Checks.iff
    | apply Checks.eq
    | apply Checks.each
    | apply Checks.member
    | apply Splitting.all
    | apply prefixTest
    | apply projectU
    | apply Switch.levels.comp
    | apply Uniform.apply₁ Primrec.list_range.to_comp
    | apply Uniform.apply₁ Computable.list_length
    | apply Uniform.apply₂ read_pr.to_comp

/-- One total program for all nodes and all proposed logs. -/
structure TreeTest where
  accepts : Node → List Rows → Bool
  comp : Computable₂ accepts
  spec : ∀ o l, accepts o l = true ↔ Good (table o) l

theorem treeTest : Nonempty TreeTest := by
  obtain ⟨test,c,e⟩ := good_check
  exact ⟨test,total c,e⟩

end LIS.Full.Splitting
