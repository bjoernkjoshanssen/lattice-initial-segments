module
public import LatticeInitialSegments.LocalRecords
public import LatticeInitialSegments.JumpGraph

/-! Both searches have unbounded use. The graph of the output is c.e. in the
input oracle by a finite witness test. A total branch output is the only
totality assumption on the functional. -/
@[expose] public section
namespace LIS
open Encodable
open scoped Computability

/-- A witness determines how much of X to read. There is no recursive bound
on how large a witness is needed for a particular input. -/
theorem Oracle.byWitness {X Y : RealSeq} {A : Type} [Primcodable A] [Inhabited A]
    {use : A → ℕ} (hu : Computable use) {R : ℕ → ℕ → A → Word → Prop}
    (test : Checks (@id ℕ) (fun _ (z : ℕ × ℕ × A × Word) => R z.1 z.2.1 z.2.2.1 z.2.2.2))
    (ok : ∀ n a, Y n = a ↔ ∃ x, R n a x (initial X (use x))) :
    oracle Y ≤ᵀ oracle X := by
  obtain ⟨f,hf,e⟩ := test
  let run := fun (i : ℕ) (w : Word) =>
    bif f 0 (i.unpair.1.unpair.1,i.unpair.1.unpair.2,unpack i.unpair.2,w) then 0 else 1
  have c : Computable₂ run := Computable.cond ((hf.compute 0).comp
    ((Code.size_pr.to_comp.comp (Code.size_pr.to_comp.comp .fst)).pair
     ((Code.bits_pr.to_comp.comp (Code.size_pr.to_comp.comp .fst)).pair
       ((unpack_pr.to_comp.comp (Code.bits_pr.to_comp.comp .fst)).pair .snd))))
    (.const 0) (.const 1)
  have u : Computable (fun i : ℕ => use (unpack i.unpair.2)) :=
    hu.comp (unpack_pr.to_comp.comp Code.bits_pr.to_comp)
  apply RecursiveIn.iff_nat.mpr
  apply Post.of_graph_ce
  apply Post.exists_ce (Post.recPrefix Computable.id u c X)
  intro i
  rw [Post.graph,ok]
  constructor
  · rintro ⟨x,hx⟩
    exact ⟨encode x,by simp [run,e,hx]⟩
  · rintro ⟨n,hn⟩
    refine ⟨unpack n,?_⟩
    simpa [run,e] using hn

namespace Tree
variable {L M : Type} [Lattice L] [BoundedOrder L] [Lattice M] [BoundedOrder M]
  {S : Space L} {D : Space M} {φ : Map M L} {T : Tree S D φ} {Ψ : Functional} {k : L}
  {Z Y : RealSeq}

/-- Search for a convergent finite answer in the prescribed projection class. -/
theorem NoConflict.forward (ns : T.NoConflict Ψ k) (hz : S.Path Z)
    (hy : Ψ.Computes (T.image Z) Y) :
    oracle Y ≤ᵀ oracle (S.tab.proj k Z) := by
  let R := fun (n a : ℕ) (x w : Word) =>
    S.Legal x ∧ S.tab.project k x = w ∧ Ψ.eval (n,T.node x) = some a
  apply Oracle.byWitness (R := R) Computable.list_length
  · let A := ℕ × ℕ × Word × Word
    have x : Computable (fun z : A => z.2.2.1) := .comp .fst (.comp .snd .snd)
    have legal := Checks.member (ix := @id ℕ) (.fixed x)
      (.fixed (S.level_comp.comp (Computable.list_length.comp x)))
    exact legal.conj ((Checks.eq (.fixed ((S.project_comp k).comp x))
        Uniform.input.right.right.right).conj
      (Checks.eq (.fixed (Ψ.comp.comp (Computable.fst.pair (T.computable.comp x))))
        (.fixed (Primrec.option_some.to_comp.comp (.comp .fst .snd)))))
  · intro i a
    constructor
    · rintro rfl
      obtain ⟨m,hm⟩ := hy i
      refine ⟨initial Z m,S.legal_of_mem (S.mem_level hz m),by simp [Table.project_initial],?_⟩
      have e := Ψ.persists (initial_prefix (T.image Z) (T.growth m)) hm
      rwa [T.image_initial hz] at e
    · rintro ⟨x,hx,e,ans⟩
      rw [← S.tab.project_initial] at e
      exact (ns.compatible hz hy hx e ans).symm

theorem candidate_checks (T : Tree S D φ) (Ψ : Functional) (k : L) :
    Checks (@id ℕ) (fun _ (z : ℕ × Word × Word) => T.Candidate Ψ k z.1 z.2.1 z.2.2) := by
  let A := ℕ × Word × Word
  have x : Computable (fun z : A => z.2.1) := .comp .fst .snd
  have len := Computable.list_length.comp x
  refine (Checks.member (.fixed x) (.fixed (S.level_comp.comp len))).conj
    ((Checks.lt Uniform.input.left (.fixed len)).conj ?_)
  refine Checks.each (R := fun _ (z : A) j => T.DecidesAt Ψ k z.2.1 z.2.2 j)
    (.fixed (Primrec.list_range.to_comp.comp (Computable.succ.comp .fst))) ?_
  let B := (A × ℕ) × Word
  have j : Computable (fun z : B => z.1.2) := .comp .snd .fst
  have u : Computable (fun z : B => z.1.1.2.1) := x.comp (.comp .fst .fst)
  have w : Computable (fun z : B => z.1.1.2.2) := .comp .snd (.comp .snd (.comp .fst .fst))
  have v : Computable (fun z : B => z.2) := .snd
  have same := Checks.eq (ix := @id ℕ) (.fixed (Primrec.list_take.to_comp.comp j v))
    (.fixed (Primrec.list_take.to_comp.comp j u))
  have matchY := (Splitting.matching T Ψ).comp
    (.fixed (((Computable.const 0).pair w).pair v))
  have next := Computable.succ.comp j
  have agree := Checks.eq (ix := @id ℕ)
    (.fixed ((S.project_comp k).comp (Primrec.list_take.to_comp.comp next u)))
    (.fixed ((S.project_comp k).comp (Primrec.list_take.to_comp.comp next v)))
  exact Checks.each (.fixed (S.level_comp.comp (len.comp .fst))) (same.imp (matchY.imp agree))

theorem OftenCovered.backward (h : T.OftenCovered Ψ k Z) (ns : T.NoConflict Ψ k)
    (hz : S.Path Z) (hy : Ψ.Computes (T.image Z) Y) :
    oracle (S.tab.proj k Z) ≤ᵀ oracle Y := by
  let R := fun (n a : ℕ) (x w : Word) =>
    T.Candidate Ψ k n x w ∧ (S.tab.project k x).getD n 0 = a
  apply Oracle.byWitness (R := R) (T.height_comp.comp Computable.list_length)
  · exact ((candidate_checks T Ψ k).comp
      (Uniform.input.left.pair Uniform.input.right.right)).conj
      (Checks.eq (.fixed ((Primrec.list_getD 0).to_comp.comp
        ((S.project_comp k).comp (.comp .fst (.comp .snd .snd))) .fst))
        Uniform.input.right.left)
  · intro n a
    constructor
    · rintro rfl
      obtain ⟨m,b,g⟩ := h.exists_candidate ns hz hy n
      exact ⟨initial Z m,by simpa only [initial_length] using g,
        by rw [S.tab.project_initial,initial_get _ b]⟩
    · rintro ⟨x,hx,rfl⟩
      exact (hx.correct ns hz hy).symm

/-- Local-record computation lemma. Only the particular branch Z needs
arbitrarily long covered prefixes. No enumeration of the records is needed. -/
theorem local_computation (ns : T.NoConflict Ψ k) (h : T.OftenCovered Ψ k Z)
    (hz : S.Path Z) (hy : Ψ.Computes (T.image Z) Y) :
    oracle Y ≡ᵀ oracle (S.tab.proj k Z) :=
  ⟨ns.forward hz hy,h.backward ns hz hy⟩

end Tree
end LIS
