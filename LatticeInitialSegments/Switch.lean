module
public import LatticeInitialSegments.Sequence

/-! Effective finite embeddings for a lattice switch. Search pairs of a
target stage and a finite vector. No coherence between coordinates is needed. -/
@[expose] public section
namespace LIS.Code
open scoped Classical

/-- Input fields are the target lattice description, the source table code,
and the map on labels (from target labels to source labels). -/
abbrev Input := ℕ × ℕ × ℕ

noncomputable def test (z : Input) (w : ℕ) : Part Bool :=
  Part.map (fun u => decide (Matches z.1 z.2.1 z.2.2 u (bits w))) (run z.1 (size w))

noncomputable def seek (z : Input) := Nat.rfind (test z)

private theorem search_map {X : Type} [Primcodable X] {r : X → ℕ →. ℕ}
    {p : X → ℕ → ℕ → Prop} (hr : Partrec₂ r)
    (hp : PrimrecPred fun y : (X × ℕ) × ℕ => p y.1.1 y.1.2 y.2) :
    Partrec fun x => Nat.rfind fun w => Part.map (fun u => decide (p x w u)) (r x w) := by
  refine Partrec.rfind (p := fun x w => Part.map (fun u => decide (p x w u)) (r x w)) ?_
  exact Partrec.map (f := fun z : X × ℕ => r z.1 z.2)
    (g := fun z u => decide (p z.1 z.2 u)) hr hp.decide.to_comp

private theorem run_input : Partrec (fun x : Input × ℕ => run x.1.1 (size x.2)) :=
    run_partrec.comp (Computable.fst.comp .fst) (size_pr.to_comp.comp .snd)

private theorem check_input : PrimrecPred (fun y : (Input × ℕ) × ℕ =>
      Matches y.1.1.1 y.1.1.2.1 y.1.1.2.2 y.2 (bits y.1.2)) :=
    matches_pr.comp ((Primrec.fst.comp (Primrec.fst.comp Primrec.fst)).pair
      ((Primrec.fst.comp (Primrec.snd.comp (Primrec.fst.comp Primrec.fst))).pair
      ((Primrec.snd.comp (Primrec.snd.comp (Primrec.fst.comp Primrec.fst))).pair
        Primrec.snd))) (bits_pr.comp (Primrec.snd.comp Primrec.fst))

theorem seek_partrec : Partrec seek := by
  have hh := search_map (X := Input) (r := fun z w => run z.1 (size w))
    (p := fun z w u => Matches z.1 z.2.1 z.2.2 u (bits w)) run_input check_input
  apply hh.of_eq
  intro z
  unfold seek test
  rfl

variable {L M : Type} [Lattice L] [BoundedOrder L] [Finite L] [Nontrivial L]
  [Lattice M] [BoundedOrder M] {d e t a : ℕ}

theorem test_iff (P : Presentation L d) (t a w : ℕ) :
    true ∈ test (d,t,a) w ↔ Matches d t a (P.seq (size w)) (bits w) := by
  unfold test
  rw [Part.eq_some_iff.mpr (P.seq_mem (size w))]
  simp [Part.mem_some_iff]

/-- Any finite source, reindexed along a bounded join map, occurs in
the target sequence. The discovered vector is an actual embedding. -/
theorem seek_total (P : Presentation L d) (Q : Presentation M e)
    (φ : Map L M) (ha : ∀ k, get a (P.idx k) = Q.idx (φ.toFun k))
    (v : Valid e t) :
    ∃ w ∈ seek (d,t,a), ∃ i : ((table Q v).pull φ).Emb (P.stage (size w)),
      ∀ x, (i.fn x).val = get (bits w) x := by
  obtain ⟨n,r,fix⟩ := encodeTable P ((table Q v).pull φ) (Equiv.refl _)
  obtain ⟨f,bound,rel⟩ := P.universal n r.valid
  have matchesF : Matches d t a (P.seq (n+1)) f := by
    constructor
    · intro x
      have h := bound (r.num x)
      rw [fix] at h
      exact h
    · intro k x y
      obtain ⟨k,rfl⟩ := P.idx.surjective k
      have h := (rel (P.idx k) (r.num x) (r.num y)).trans (r.spec k x y)
      rw [fix,fix] at h
      rw [ha]
      exact h
  have dom : (seek (d,t,a)).Dom := by
    apply Nat.rfind_dom.mpr
    refine ⟨Nat.pair (n+1) f,(test_iff P _ _ _).mpr ?_,?_⟩
    · simpa only [size,bits,Nat.unpair_pair] using matchesF
    · intro m _
      exact (P.seq_mem (size m)).choose
  obtain ⟨w,hw⟩ := Part.dom_iff_mem.mp dom
  have g := (test_iff P t a w).mp (Nat.rfind_spec hw)
  let j : Fin (size t) → Fin (size (P.seq (size w))) := fun x => ⟨get (bits w) x,g.1 x⟩
  have ex : ∀ k x y, (P.stage (size w)).rel k (j x) (j y) ↔
      ((table Q v).pull φ).rel k x y := by
    intro k x y
    have h := g.2 (P.idx k) x y
    rw [ha] at h
    exact h
  exact ⟨w,hw,embedding j ex,fun _ => rfl⟩

/-- The canonical code for a map of numbered lattices. -/
def mapCode (P : Presentation L d) (Q : Presentation M e) (φ : Map L M) :=
  pack fun i => (Q.idx (φ.toFun (P.idx.symm i))).val

variable [Finite M] [Nontrivial M]

noncomputable def switch (P : Presentation L d) (Q : Presentation M e)
    (φ : Map L M) (n : ℕ) :=
  (seek_total P Q φ (a := mapCode P Q φ) (by intro k; simp [mapCode]) (Q.valid n)).choose

theorem switch_computable (P : Presentation L d) (Q : Presentation M e) (φ : Map L M) :
    Computable (switch P Q φ) :=
  (seek_partrec.comp ((Computable.const d).pair
    (Q.seq_computable.pair (Computable.const (mapCode P Q φ))))).of_eq_tot
      (fun n => (seek_total P Q φ (a := mapCode P Q φ)
        (by intro k; simp [mapCode]) (Q.valid n)).choose_spec.1)

theorem switch_spec (P : Presentation L d) (Q : Presentation M e) (φ : Map L M) (n : ℕ) :
    ∃ i : ((Q.stage n).pull φ).Emb (P.stage (size (switch P Q φ n))),
      ∀ x, (i.fn x).val = get (bits (switch P Q φ n)) x :=
  (seek_total P Q φ (a := mapCode P Q φ) (by intro k; simp [mapCode]) (Q.valid n)).choose_spec.2

end LIS.Code
