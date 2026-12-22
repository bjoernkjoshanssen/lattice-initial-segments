module
public import LatticeInitialSegments.TotalitySearch
public import LatticeInitialSegments.Stability

/-! Uniform tests for convergence and splitting, with fixed presentation
and schedule and variable indices for the tree and functional. -/
@[expose] public section
namespace LIS
open Code.Presentation

theorem Checks.mem {I : Type*} {B A : Type} [Primcodable B] [Primcodable A] {ix : I → B} :
    Checks ix (fun _ (z : List A × A) => z.2 ∈ z.1) :=
  .fixed ((Primrec.eq (α := A)).exists_mem_list.of_eq (by simp))

theorem Checks.equal {I : Type*} {B A : Type} [Primcodable B] [Primcodable A] {ix : I → B} :
    Checks ix (fun _ (z : A × A) => z.1 = z.2) := .fixed Primrec.eq

theorem descend_pr : Primrec₂ descend :=
  (Primrec.list_append.comp (.comp .fst .fst) (.comp .fst .snd)).pair
    (Primrec.nat_add.comp (.comp .snd .fst) (.comp .snd .snd))

variable {L M : Type} [Lattice L] [BoundedOrder L] [Finite L] [Nontrivial L]
  [Lattice M] [BoundedOrder M] {d : ℕ} (P : Code.Presentation L d) (c : Schedule)
  (D : Space M) (φ : Map M L)

structure RestrictionTask where
  T : Tree (P.alphabet c) D φ
  Ψ : Functional
  ix : Program × Program
  nodes : Index ix.1 T.node
  functional : Index ix.2 Ψ.eval

@[instance_reducible] noncomputable def labelCoding (L : Type) [Finite L] : Primcodable L := by
  let _ := Fintype.ofFinite L
  exact Primcodable.ofEquiv _ (Fintype.equivFin L)

theorem tailLevels : Computable (fun z : Cut × ℕ => (P.tailSpace c z.1).level z.2) := by
  apply Computable.nat_rec (h := fun (z : Cut × ℕ) (p : ℕ × List Word) =>
    Space.expand ((P.tailSpace c z.1).width p.1) p.2) Computable.snd (.const [[]])
  apply Space.expand_pr.to_comp.comp _ (.comp .snd .snd)
  apply Code.size_pr.to_comp.comp
  apply P.seq_computable.comp
  exact Primrec.nat_sub.to_comp.comp (c.comp.comp (Primrec.nat_add.to_comp.comp
    (Computable.list_length.comp (.comp .fst (.comp .fst .fst))) (.comp .fst .snd)))
    (.comp .snd (.comp .fst .fst))

theorem allProjects [Primcodable L] :
    Computable (fun z : L × Word => P.unionTable.project z.1 z.2) := by
  choose a ha using fun k => index_exists (P.project_comp k)
  have u : Uniform id (fun k => P.unionTable.project k) :=
    .fromIndex (Primrec.dom_finite a).to_comp ha
  obtain ⟨g,hg,e⟩ := u
  exact hg.of_eq_tot (fun x => Part.eq_some_iff.mp (e x.1 x.2))

namespace RestrictionTask
variable {P c D φ}
local notation "Task" => RestrictionTask P c D φ
local notation "idx" => (@RestrictionTask.ix L M _ _ _ _ _ _ d P c D φ)

theorem descriptions (T : Tree (P.alphabet c) D φ) (Ψ : Functional) :
    ∃ i : Task, i.T = T ∧ i.Ψ = Ψ := by
  obtain ⟨a,ha⟩ := index_exists T.computable
  obtain ⟨b,hb⟩ := index_exists Ψ.comp
  exact ⟨⟨T,Ψ,(a,b),ha,hb⟩,rfl,rfl⟩

/-- Compile the selected restriction without further oracle calls. -/
theorem restrictionIndex :
    ∃ code : (Program × Program) × Cut → Program, Primrec code ∧
      ∀ (i : Task) (r : Cut) (h : (P.alphabet c).Legal r.1),
        Index (code (i.ix,r)) (i.T.comp (P.restriction c r.1 h r.2)).node := by
  let desc := fun z : Task × Cut => (z.1.ix,z.2)
  have node : Uniform desc (fun z => z.1.T.node) :=
    .fromIndex (.comp .fst .fst) (fun z => z.1.nodes)
  have stem : Uniform desc (fun z (_ : Word) => z.2.1) :=
    ⟨_,(Computable.fst.comp (Computable.snd.comp Computable.fst)).partrec,fun _ _ => rfl⟩
  have append : Uniform desc (fun _ (z : Word × Word) => z.1 ++ z.2) :=
    .fixed Computable.list_append
  obtain ⟨code,hc,e⟩ := (node.comp (append.comp (stem.pair (.fixed .id)))).compile
  exact ⟨code,hc,fun i r _ => e (i,r)⟩

theorem legal : Checks idx (fun _ w => (P.alphabet c).Legal w) :=
  Checks.mem.comp (.fixed (((P.alphabet c).level_comp.comp Computable.list_length).pair .id))

theorem tailLegal : Checks idx (fun _ (z : Cut × Word) => (P.tailSpace c z.1).Legal z.2) :=
  Checks.mem.comp (.fixed (((tailLevels P c).comp (Computable.fst.pair
    (Computable.list_length.comp .snd))).pair .snd))

theorem observe : Uniform idx (fun i (z : Cut × ℕ × Word) =>
    i.Ψ.eval (z.2.1,i.T.node (z.1.1 ++ z.2.2))) := by
  have node : Uniform idx (fun i => i.T.node) := .fromIndex .fst nodes
  have eval : Uniform idx (fun i => i.Ψ.eval) := .fromIndex .snd functional
  exact eval.comp ((Uniform.fixed (.comp .fst .snd)).pair (node.comp
    (.fixed (Computable.list_append.comp (.comp .fst .fst) (.comp .snd .snd)))))

theorem convergence : Checks idx (fun i (z : Cut × ℕ × Word) =>
    Converges i.T i.Ψ z.1 z.2.1 z.2.2) :=
  (tailLegal.comp (.fixed (Computable.fst.pair (.comp .snd .snd)))).conj
    (Checks.equal.comp (observe.pair (.fixed (.const none)))).neg

theorem splitting [Primcodable L] : Checks idx (fun i (z : Cut × L × Witness) =>
    Split i.T i.Ψ z.1 z.2.1 z.2.2) := by
  let Z := Cut × L × Witness
  have r : Uniform idx (fun _ (z : Z) => z.1) := .fixed .fst
  have k : Uniform idx (fun _ (z : Z) => z.2.1) := .fixed (.comp .fst .snd)
  have x : Uniform idx (fun _ (z : Z) => z.2.2.1) := .fixed (.comp .fst (.comp .snd .snd))
  have y : Uniform idx (fun _ (z : Z) => z.2.2.2.1) :=
    .fixed (.comp .fst (.comp .snd (.comp .snd .snd)))
  have n : Uniform idx (fun _ (z : Z) => z.2.2.2.2) :=
    .fixed (.comp .snd (.comp .snd (.comp .snd .snd)))
  have a := observe.comp (r.pair (n.pair x))
  have b := observe.comp (r.pair (n.pair y))
  have proj : Uniform idx (fun _ (z : L × Word) => P.unionTable.project z.1 z.2) :=
    .fixed (allProjects P)
  exact (tailLegal.comp (r.pair x)).conj ((tailLegal.comp (r.pair y)).conj
    ((Checks.equal.comp ((proj.comp (k.pair x)).pair (proj.comp (k.pair y)))).conj
    ((Checks.equal.comp (a.pair (.fixed (.const none)))).neg.conj
    ((Checks.equal.comp (b.pair (.fixed (.const none)))).neg.conj
    (Checks.equal.comp (a.pair b)).neg))))

end RestrictionTask
end LIS
