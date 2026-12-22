module
public import LatticeInitialSegments.Oracle
public import LatticeInitialSegments.Union

/-! Least representatives for the nested tables. Every finite alphabet
is an initial interval, so the global least representative works at every stage. -/
@[expose] public section
namespace LIS
open scoped Classical Computability

theorem map_computable {A B : Type} [Primcodable A] [Primcodable B]
    [Inhabited A] {f : A → B} (hf : Computable f) :
    Computable (List.map f) := by
  let step := fun (xs : List A) (p : ℕ × List B) => p.2 ++ [f (xs.getD p.1 default)]
  have h : Computable₂ step := Computable.list_concat.comp (Computable.snd.comp .snd)
    (hf.comp ((Primrec.list_getD default).to_comp.comp Computable.fst (Computable.fst.comp .snd)))
  refine (Computable.nat_rec Computable.list_length (.const []) h).of_eq ?_
  intro xs
  suffices ∀ n ≤ xs.length, Nat.rec ([] : List B) (fun i ys => step xs (i,ys)) n =
      (xs.take n).map f by simpa using this xs.length le_rfl
  intro n hn
  induction n with
  | zero => simp
  | succ n ih =>
    have e : n < xs.length := hn
    rw [List.take_succ_eq_append_getElem e,List.map_append]
    simp only [ih (by omega)]
    simp only [step,List.map_cons,List.map_nil,List.getD_eq_getElem?_getD,
      List.getElem?_eq_getElem e,Option.getD_some]

namespace Table
variable {L : Type} [Lattice L] [BoundedOrder L] (T : Table L ℕ)

noncomputable def rep (k : L) (x : ℕ) :=
  Nat.find (show ∃ y, T.rel k x y from ⟨x,(T.laws.eqv k).refl _⟩)

theorem rep_rel (k : L) (x : ℕ) : T.rel k x (T.rep k x) :=
  Nat.find_spec (show ∃ y, T.rel k x y from ⟨x,(T.laws.eqv k).refl _⟩)

theorem rep_min {k : L} {x y : ℕ} (h : T.rel k x y) : T.rep k x ≤ y :=
  Nat.find_min' _ h

theorem rep_le (k : L) (x : ℕ) : T.rep k x ≤ x := T.rep_min ((T.laws.eqv k).refl x)

theorem rep_eq (k : L) (x y : ℕ) : T.rep k x = T.rep k y ↔ T.rel k x y := by
  have E := T.laws.eqv k
  constructor
  · intro h
    exact E.trans (T.rep_rel k x) (E.symm (h.symm ▸ T.rep_rel k y))
  · intro h
    exact le_antisymm (T.rep_min (E.trans h (T.rep_rel k y)))
      (T.rep_min (E.trans (E.symm h) (T.rep_rel k x)))

@[simp] theorem rep_top (x : ℕ) : T.rep ⊤ x = x :=
  ((T.laws.one _ _).mp (T.rep_rel ⊤ x)).symm

@[simp] theorem rep_bot (x : ℕ) : T.rep ⊥ x = 0 :=
  Nat.eq_zero_of_le_zero (T.rep_min (T.laws.zero x 0))

theorem rep_computable (k : L) (h : ∃ f : ℕ × ℕ → Bool, Computable f ∧
    ∀ x y, f (x,y) = true ↔ T.rel k x y) : Computable (T.rep k) := by
  obtain ⟨f,c,e⟩ := h
  have g : Partrec fun x => Nat.rfind (fun y => Part.some (f (x,y))) :=
    Partrec.rfind (p := fun x y => Part.some (f (x,y))) c.partrec
  apply g.of_eq_tot
  intro x
  apply Nat.mem_rfind.mpr
  refine ⟨Part.mem_some_iff.mpr ((e x _).mpr (T.rep_rel k x)).symm,?_⟩
  intro y hy
  apply Part.mem_some_iff.mpr
  cases h : f (x,y) with
  | false => rfl
  | true => exact (Nat.not_le_of_gt hy (T.rep_min ((e x y).mp h))).elim

noncomputable def proj (k : L) (X : RealSeq) : RealSeq := T.rep k ∘ X

noncomputable def project (k : L) : Word → Word := List.map (T.rep k)

theorem project_initial (k : L) (X : RealSeq) (n : ℕ) :
    T.project k (initial X n) = initial (T.proj k X) n := by
  simp [project,initial,proj]

theorem project_eq (k : L) (x y : Word) :
    T.project k x = T.project k y ↔ x.length = y.length ∧
      ∀ i, i < x.length → T.rel k (x.getD i 0) (y.getD i 0) := by
  constructor
  · intro h
    have l : x.length = y.length := by simpa [project] using congrArg List.length h
    refine ⟨l,fun i hi => ?_⟩
    have hj : i < y.length := l ▸ hi
    apply (T.rep_eq _ _ _).mp
    simpa [project,List.getD,hi,hj] using congrArg (fun w : Word => w.getD i 0) h
  · rintro ⟨l,h⟩
    apply List.ext_getElem (by simp [project,l])
    intro i hi hj
    simp only [project,List.length_map] at hi hj
    simpa [project,List.getD,hi,hj] using (T.rep_eq _ _ _).mpr (h i hi)

end Table

namespace Code.Presentation
variable {L : Type} [Lattice L] [BoundedOrder L] [Finite L] [Nontrivial L]
  {d : ℕ} (P : Presentation L d)

theorem rep_comp (k : L) : Computable (P.unionTable.rep k) :=
  P.unionTable.rep_computable k (P.decidable_agreement k)

theorem project_comp (k : L) : Computable (P.unionTable.project k) :=
  map_computable (P.rep_comp k)

theorem projection_mono {k l : L} (h : k ≤ l) (X : RealSeq) :
    oracle (P.unionTable.proj k X) ≤ᵀ oracle (P.unionTable.proj l X) := by
  let D : Decoder := ⟨Nat.succ,fun n w => P.unionTable.rep k (w.getD n 0),
    Computable.succ,(P.rep_comp k).comp ((Primrec.list_getD 0).to_comp.comp .snd .fst)⟩
  apply Decoder.reduces (D := D)
  intro n
  change P.unionTable.rep k ((initial _ (n+1)).getD n 0) = _
  rw [initial_get _ (Nat.lt_succ_self n)]
  exact ((P.unionTable.rep_eq _ _ _).mpr (P.unionTable.antitone h
    (P.unionTable.rep_rel l (X n)))).symm

end Code.Presentation
end LIS
