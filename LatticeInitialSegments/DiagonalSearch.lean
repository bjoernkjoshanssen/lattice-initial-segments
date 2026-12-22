module
public import LatticeInitialSegments.JumpSearch
public import LatticeInitialSegments.Diagonal

/-! Uniform diagonalization from indices for legal levels, nodes, the two
projections and a finite-oracle functional. -/
@[expose] public section
namespace LIS.Diagonal
open Encodable

abbrev Description := Program × Program × Program × Program × Program

structure Task where
  L : Type
  [lat : Lattice L]
  [ord : BoundedOrder L]
  M : Type
  [latM : Lattice M]
  [ordM : BoundedOrder M]
  φ : Map M L
  src : Space L
  dst : Space M
  T : Tree src dst φ
  a : M
  b : M
  Ψ : Functional
  ix : Description
  levels : Index ix.1 src.level
  nodes : Index ix.2.1 T.node
  left : Index ix.2.2.1 (dst.tab.project a)
  right : Index ix.2.2.2.1 (dst.tab.project b)
  functional : Index ix.2.2.2.2 Ψ.eval

attribute [local instance] Task.lat Task.ord Task.latM Task.ordM

def word (n : ℕ) := (decode (α := Word) n).getD []
def stem (n : ℕ) := word (Code.size n)
def query (n : ℕ) := Code.bits n

theorem word_pr : Primrec word :=
  Primrec.option_getD.comp Primrec.decode (.const [])

abbrev Data := (List Word × Word) × (ℕ × ℕ) × (List Word × Word) × (Option ℕ × ℕ)

def good (z : Data) : Prop :=
  z.1.2 ∈ z.1.1 ∧ z.2.1.1 < z.2.1.2 ∧
  (z.2.2.1.2 ∈ z.2.2.1.1 → z.2.2.2.1 ≠ some z.2.2.2.2)

private theorem member : PrimrecRel (fun xs : List Word => fun x => x ∈ xs) :=
  (Primrec.eq (α := Word)).exists_mem_list.of_eq (by simp)

theorem good_pr : PrimrecPred good := by
  have a : PrimrecPred (fun z : Data => z.1.2 ∈ z.1.1) :=
    member.comp (.comp .fst .fst) (.comp .snd .fst)
  have b : PrimrecPred (fun z : Data => z.2.1.1 < z.2.1.2) :=
    Primrec.nat_lt.comp (.comp .fst (.comp .fst .snd)) (.comp .snd (.comp .fst .snd))
  have l : Primrec (fun z : Data => z.2.2.1) := .comp .fst (.comp .snd .snd)
  have r : Primrec (fun z : Data => z.2.2.2) := .comp .snd (.comp .snd .snd)
  have c := member.comp (Primrec.fst.comp l) (Primrec.snd.comp l)
  have d := Primrec.eq.comp (Primrec.fst.comp r) (Primrec.option_some.comp (Primrec.snd.comp r))
  exact (a.and (b.and (c.and d).not)).of_eq (fun _ => by simp [good])

noncomputable def data (i : Task) (z : ℕ × ℕ) : Data :=
  let x := stem z.1
  let y := query z.1
  let w := x ++ word z.2
  ((i.src.level x.length,x),(y,(i.T.node x).length),(i.src.level w.length,w),
    i.Ψ.eval (y,i.dst.tab.project i.b (i.T.node w)),
    (i.dst.tab.project i.a (i.T.node x)).getD y 0)

theorem data_uniform : Uniform Task.ix data := by
  have lev : Uniform Task.ix (fun i => i.src.level) := .fromIndex .fst Task.levels
  have node : Uniform Task.ix (fun i => i.T.node) := .fromIndex (.comp .fst .snd) Task.nodes
  have left : Uniform Task.ix (fun i => i.dst.tab.project i.a) :=
    .fromIndex (.comp .fst (.comp .snd .snd)) Task.left
  have right : Uniform Task.ix (fun i => i.dst.tab.project i.b) :=
    .fromIndex (.comp .fst (.comp .snd (.comp .snd .snd))) Task.right
  have eval : Uniform Task.ix (fun i => i.Ψ.eval) :=
    .fromIndex (.comp .snd (.comp .snd (.comp .snd .snd))) Task.functional
  have x : Uniform Task.ix (fun _ (z : ℕ × ℕ) => stem z.1) :=
    .fixed ((word_pr.comp (Code.size_pr.comp Primrec.fst)).to_comp)
  have y : Uniform Task.ix (fun _ (z : ℕ × ℕ) => query z.1) :=
    .fixed (Code.bits_pr.comp Primrec.fst).to_comp
  have w : Uniform Task.ix (fun _ (z : ℕ × ℕ) => stem z.1 ++ word z.2) :=
    .fixed (Primrec.list_append.comp (word_pr.comp (Code.size_pr.comp Primrec.fst))
      (word_pr.comp Primrec.snd)).to_comp
  have len : Uniform Task.ix (fun _ => @List.length ℕ) := .fixed Computable.list_length
  have read : Uniform Task.ix (fun _ (p : Word × ℕ) => p.1.getD p.2 0) :=
    .fixed (Primrec.list_getD 0).to_comp
  exact ((lev.comp (len.comp x)).pair x).pair ((y.pair (len.comp (node.comp x))).pair
    (((lev.comp (len.comp w)).pair w).pair
      ((eval.comp (y.pair (right.comp (node.comp w)))).pair
        (read.comp ((left.comp (node.comp x)).pair y)))))

open scoped Classical in
noncomputable def test (i : Task) (z : ℕ × ℕ) := decide (¬ good (data i z))

theorem test_uniform : Uniform Task.ix test := by
  classical
  exact (Uniform.fixed good_pr.not.decide.to_comp).comp data_uniform

theorem test_spec (i : Task) (n : ℕ) :
    (∀ m, test i (n,m) = false) ↔ i.T.Cert i.a i.b i.Ψ (stem n) (query n) := by
  simp only [test,decide_eq_false_iff_not,not_not]
  constructor
  · intro h
    refine ⟨(h 0).1,(h 0).2.1,?_⟩
    intro z
    have e := (h (encode z)).2.2
    simpa only [data,word,encodek,Option.getD_some,Space.Legal] using e
  · intro h m
    exact ⟨h.1,h.2.1,h.2.2 (word m)⟩

/-- The search oracle is the universal halting set. Only legal descriptions
with a separating pair of labels are promised a result. -/
theorem uniform :
    ∃ search : ℕ →. ℕ, RecursiveIn {oracle halts} search ∧
      ∀ i : Task, (∃ x y, i.T.Cert i.a i.b i.Ψ x y) →
        ∃ n ∈ search (encode i.ix), i.T.Cert i.a i.b i.Ψ (stem n) (query n) := by
  obtain ⟨search,h,spec⟩ := test_uniform.piOne
  refine ⟨search,h,?_⟩
  rintro i ⟨x,y,hxy⟩
  have ex : ∃ n, ∀ m, test i (n,m) = false := by
    refine ⟨Nat.pair (encode x) y,(test_spec _ _).mpr ?_⟩
    simpa [stem,query,word,Code.size,Code.bits] using hxy
  obtain ⟨n,hn,e⟩ := spec i ex
  exact ⟨n,hn,(test_spec _ _).mp e⟩

theorem descriptions {L : Type} [Lattice L] [BoundedOrder L]
    {M : Type} [Lattice M] [BoundedOrder M] {S : Space L} {D : Space M} {φ : Map M L}
    (T : Tree S D φ) (a b : M) (Ψ : Functional) :
    ∃ z : Description, Index z.1 S.level ∧ Index z.2.1 T.node ∧
      Index z.2.2.1 (D.tab.project a) ∧ Index z.2.2.2.1 (D.tab.project b) ∧
      Index z.2.2.2.2 Ψ.eval := by
  obtain ⟨l,hl⟩ := index_exists S.level_comp
  obtain ⟨t,ht⟩ := index_exists T.computable
  obtain ⟨u,hu⟩ := index_exists (D.project_comp a)
  obtain ⟨v,hv⟩ := index_exists (D.project_comp b)
  obtain ⟨f,hf⟩ := index_exists Ψ.comp
  exact ⟨(l,t,u,v,f),hl,ht,hu,hv,hf⟩

/-- Lemma 3.6, including uniformity over the five input programs.
The returned natural number codes the stem and a coordinate of failure. -/
theorem lemma36 :
    ∃ search : ℕ →. ℕ, RecursiveIn {oracle halts} search ∧
    ∀ {L : Type} [Lattice L] [BoundedOrder L] [Finite L] [Nontrivial L]
      {d : ℕ} (P : Code.Presentation L d) (c : Schedule) {D : Space L}
      (T : Tree (P.alphabet c) D (Map.ident L)) {a b : L}, ¬ a ≤ b →
      ∀ (Ψ : Functional) (z : Description),
      Index z.1 (P.alphabet c).level → Index z.2.1 T.node →
      Index z.2.2.1 (D.tab.project a) → Index z.2.2.2.1 (D.tab.project b) →
      Index z.2.2.2.2 Ψ.eval →
      ∃ n ∈ search (encode z), ∃ h : (P.alphabet c).Legal (stem n),
        ∀ Y, (T.extend (stem n) h).Branch Y →
          ¬ Ψ.Computes (D.tab.proj b Y) (D.tab.proj a Y) := by
  obtain ⟨search,h,spec⟩ := uniform
  refine ⟨search,h,?_⟩
  intro L _ _ _ _ d P c D T a b bad Ψ z l t u v f
  let i : Task := {
    L := L, M := L, φ := Map.ident L, src := P.alphabet c, dst := D, T := T, a := a, b := b, Ψ := Ψ, ix := z,
    levels := l, nodes := t, left := u, right := v, functional := f }
  obtain ⟨n,hn,e⟩ := spec i (P.diagonal c T bad Ψ)
  exact ⟨n,hn,e.1,fun _ g => T.defeats a b Ψ e g⟩

end LIS.Diagonal
