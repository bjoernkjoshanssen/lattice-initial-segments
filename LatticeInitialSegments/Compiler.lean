module
public import LatticeInitialSegments.Functional
public import LatticeInitialSegments.Transfer

/-! The uniformity clause of Lemma 3.5. An input description consists of
ordinary program indices for source levels, the tree, and both word projections.
No test for totality or validity of a description is performed. -/
@[expose] public section
namespace LIS

namespace Uniform
variable {I : Type*} {P : Type} [Primcodable P] {ix : I → P}

theorem readLevel {levels : I → ℕ → List Word} {key value : I → Word → Word}
    (l : Uniform ix levels) (k : Uniform ix key) (v : Uniform ix value) :
    Uniform ix (fun i (z : ℕ × Word) => decodeLevel (levels i) (key i) (value i) z.1 z.2) := by
  have n : Uniform ix (fun _ => @Prod.fst ℕ Word) := fixed Computable.fst
  have w : Uniform ix (fun _ => @Prod.snd ℕ Word) := fixed Computable.snd
  have rows := (k.pair v).listMap.comp (l.comp ((fixed Computable.succ).comp n))
  have get : Computable (fun p : Word × ℕ => p.1.getD p.2 0) :=
    (Primrec.list_getD 0).to_comp
  have look : Computable (fun p : Word × Rows => lookup p.1 p.2) := lookup_pr.to_comp
  exact (fixed get).comp (((fixed look).comp (w.pair rows)).pair n)

end Uniform

abbrev Description := Program × Program × Program × Program

/-- Quantifying over instances allows a single pair of compilers to work
for different lattices, trees, alphabets and numberings. -/
structure Instance where
  L : Type
  M : Type
  [latL : Lattice L]
  [ordL : BoundedOrder L]
  [latM : Lattice M]
  [ordM : BoundedOrder M]
  src : Space M
  dst : Space L
  φ : Map L M
  tree : Tree src dst φ
  k : L
  ix : Description
  levels : Index ix.1 src.level
  nodes : Index ix.2.1 tree.node
  source : Index ix.2.2.1 (src.tab.project (φ.toFun k))
  target : Index ix.2.2.2 (dst.tab.project k)

attribute [local instance] Instance.latL Instance.latM Instance.ordL Instance.ordM

namespace Instance

theorem descriptions {L M : Type} [Lattice L] [BoundedOrder L] [Lattice M] [BoundedOrder M]
    {S : Space M} {D : Space L} {φ : Map L M} (T : Tree S D φ) (k : L) :
    ∃ z : Description, Index z.1 S.level ∧ Index z.2.1 T.node ∧
      Index z.2.2.1 (S.tab.project (φ.toFun k)) ∧ Index z.2.2.2 (D.tab.project k) := by
  obtain ⟨l,hl⟩ := index_exists S.level_comp
  obtain ⟨t,ht⟩ := index_exists T.computable
  obtain ⟨s,hs⟩ := index_exists (S.project_comp (φ.toFun k))
  obtain ⟨d,hd⟩ := index_exists (D.project_comp k)
  exact ⟨(l,t,s,d),hl,ht,hs,hd⟩

theorem levelsU : Uniform ix (fun i => i.src.level) :=
  .fromIndex Computable.fst levels

theorem nodesU : Uniform ix (fun i => i.tree.node) :=
  .fromIndex (Computable.fst.comp .snd) nodes

theorem sourceU : Uniform ix (fun i => i.src.tab.project (i.φ.toFun i.k)) :=
  .fromIndex (Computable.fst.comp (Computable.snd.comp .snd)) source

theorem targetU : Uniform ix (fun i => i.dst.tab.project i.k) :=
  .fromIndex (Computable.snd.comp (Computable.snd.comp .snd)) target

theorem forwardU : Uniform ix (fun i => (i.tree.forward i.k).eval) :=
  Uniform.functional (D := fun i : Instance => i.tree.forward i.k) (.fixed Computable.succ)
    (Uniform.readLevel levelsU sourceU (targetU.comp nodesU))

theorem backwardU : Uniform ix (fun i => (i.tree.backward i.k).eval) := by
  have zeroWord : Computable (fun n => initial (fun _ => 0) (n+1)) :=
    (map_computable (Computable.const 0)).comp (Primrec.list_range.to_comp.comp Computable.succ)
  exact Uniform.functional (D := fun i : Instance => i.tree.backward i.k)
    ((Uniform.fixed Computable.list_length).comp (nodesU.comp (.fixed zeroWord)))
    (Uniform.readLevel levelsU (targetU.comp nodesU) sourceU)

/-- Compile both finite oracle programs by primitive recursive operations
on indices. Correctness on every branch uses the same two indices. -/
theorem compile :
    ∃ F G : Description → Program, Primrec F ∧ Primrec G ∧
      ∀ i : Instance, Index (F i.ix) (i.tree.forward i.k).eval ∧
        Index (G i.ix) (i.tree.backward i.k).eval := by
  obtain ⟨F,hF,f⟩ := forwardU.compile
  obtain ⟨G,hG,g⟩ := backwardU.compile
  exact ⟨F,G,hF,hG,fun i => ⟨f i,g i⟩⟩

end Instance

/-- For fixed alphabets and label map, only the node program and the
finite label are needed. The output programs act on (query, oracle word). -/
theorem Tree.uniform_indices {L M : Type} [Lattice L] [BoundedOrder L]
    [Lattice M] [BoundedOrder M] (S : Space M) (D : Space L) (φ : Map L M)
    {m : ℕ} (label : Fin m → L) :
    ∃ F G : Program → Fin m → Program, Primrec₂ F ∧ Primrec₂ G ∧
      ∀ (T : Tree S D φ) t, Index t T.node → ∀ j,
        Index (F t j) (T.forward (label j)).eval ∧ Index (G t j) (T.backward (label j)).eval := by
  obtain ⟨F,G,hF,hG,h⟩ := Instance.compile
  obtain ⟨l,hl⟩ := index_exists S.level_comp
  choose s hs using fun j => index_exists (S.project_comp (φ.toFun (label j)))
  choose d hd using fun j => index_exists (D.project_comp (label j))
  let desc := fun (z : Program × Fin m) => (l,z.1,s z.2,d z.2)
  have pr : Primrec desc := (Primrec.const l).pair (Primrec.fst.pair
    (((Primrec.dom_finite s).comp Primrec.snd).pair ((Primrec.dom_finite d).comp Primrec.snd)))
  refine ⟨fun t j => F (desc (t,j)),fun t j => G (desc (t,j)),hF.comp pr,hG.comp pr,?_⟩
  intro T t ht j
  exact h {
    L := L, M := M, src := S, dst := D, φ := φ, tree := T, k := label j,
    ix := desc (t,j), levels := hl, nodes := ht, source := hs j, target := hd j }

end LIS
