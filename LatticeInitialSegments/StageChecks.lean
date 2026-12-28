module
public import LatticeInitialSegments.StageLabels

/-! Uniform finite tests, including both delays and quantification over
all labels in a varying lattice. -/
@[expose] public section
namespace LIS.Full.Splitting
open Guess

variable {A B : Type} [Primcodable A] [Primcodable B]
  {s x y : Node → A → Word} {i a b : Node → A → ℕ}

theorem total {f : Node → A → B} (h : Uniform id f) :
    Computable (fun z : Node × A => f z.1 z.2) := by
  obtain ⟨_,c,e⟩ := h
  exact c.of_eq_tot (fun z => Part.eq_some_iff.mp (e z.1 z.2))

theorem nodeU : Uniform (@id Node) (fun o (_ : A) => o) := .param Computable.id

theorem projectU (ha : Uniform id a) (hx : Uniform id x) :
    Uniform id (fun o z => (table o).unionTable.project (element o (a o z)) (x o z)) := by
  have t := Uniform.apply₁ project_comp (nodeU.pair (ha.pair hx))
  exact t

theorem rel (hi : Uniform id i) (ha : Uniform id a) (hb : Uniform id b) :
    Checks id (fun o z => (table o).unionTable.rel (element o (i o z)) (a o z) (b o z)) := by
  have one : Computable (fun a : ℕ => [a]) :=
    (Primrec.list_cons.comp Primrec.id (.const [])).to_comp
  simpa [Table.project,Table.rep_eq] using
    Checks.eq (projectU hi (Uniform.apply₁ one ha)) (projectU hi (Uniform.apply₁ one hb))

theorem meetU (ha : Uniform id a) (hb : Uniform id b) :
    Uniform id (fun o z => infimum o (a o z) (b o z)) := by
  have t := Uniform.apply₁ infimum_comp (nodeU.pair (ha.pair hb))
  exact t

theorem below (ha : Uniform id a) (hb : Uniform id b) :
    Checks id (fun o z => element o (a o z) ≤ element o (b o z)) := by
  have test := Checks.eq (meetU ha hb) (Uniform.apply₂ normalize_comp nodeU ha)
  have eq (o : Node) (n m : ℕ) :
      infimum o n m = normalize o n ↔ element o n ≤ element o m := by
    rw [infimum_eq,← inf_eq_left]
    constructor
    · intro h
      rw [← element_num (element o n ⊓ element o m),h,← num_element o n,element_num]
    · intro h
      rw [h,num_element]
  simpa only [eq] using test

theorem all [Inhabited A] {R : (o : Node) → A → Stage o → Prop}
    (test : Checks (@id Node) (fun o (z : A × ℕ) => R o z.1 (element o z.2))) :
    Checks (@id Node) (fun o z => ∀ k, R o z k) := by
  have h := Checks.each (R := fun o x n => R o x (element o n))
    (Uniform.param (Primrec.list_range.to_comp.comp count_comp)) test
  have eq (o : Node) (z : A) :
      (∀ i ∈ List.range (count o), R o z (element o i)) ↔ ∀ k, R o z k :=
    ⟨fun p k => by simpa using p (num k) (List.mem_range.mpr (num_lt k)),
      fun p i _ => p _⟩
  simpa only [id_eq,eq] using h

theorem widthU (hi : Uniform id i) :
    Uniform id (fun o z => Code.size ((table o).seq (i o z))) := by
  have t := Uniform.apply₁ Split.width_comp (nodeU.pair hi)
  exact t

theorem tail : Checks (@id Node) (fun o (z : Cut × Word) =>
    Tail (table o) z.1.1.length z.1.2 z.2) := by
  let T := Cut × Word
  have z : Uniform (@id Node) (fun _ => @id (T × ℕ)) := .input
  have n := Uniform.apply₁ Computable.list_length z.left.left.left
  have idx := Uniform.apply₂ Primrec.nat_sub.to_comp
    (Uniform.apply₂ Primrec.nat_add.to_comp n z.right) z.left.left.right
  have letter := Uniform.apply₂ (Primrec.list_getD 0).to_comp z.left.right z.right
  have l : Uniform (@id Node) (fun _ (x : T) => List.range x.2.length) :=
    .fixed (Primrec.list_range.to_comp.comp (Computable.list_length.comp .snd))
  have h := Checks.each (R := fun o (x : T) j =>
    x.2.getD j 0 < Code.size ((table o).seq (x.1.1.length+j-x.1.2))) l
    (Checks.lt letter (widthU idx))
  simpa only [Tail,Code.Presentation.Fits,List.mem_range] using h

theorem tailU (hs : Uniform id s) (hi : Uniform id i) (hx : Uniform id x) :
    Checks id (fun o z => Tail (table o) (s o z).length (i o z) (x o z)) :=
  tail.comp ((hs.pair hi).pair hx)

/-- Check the promise before searching so even junk reply lists yield a
total controller. -/
theorem choose [Inhabited B] {G : Node → A → Prop} {R : Node → A → B → Prop}
    (guard : Checks id G) (test : Checks id (fun o (z : A × B) => R o z.1 z.2))
    (ok : ∀ o a, G o a → ∃ b, R o a b) :
    ∃ f, Uniform id f ∧ ∀ o a, G o a → R o a (f o a) := by
  apply Checks.search (R := fun o a b => G o a → R o a b)
    ((guard.comp Uniform.input.left).imp test)
  intro o a
  by_cases g : G o a
  · obtain ⟨b,h⟩ := ok o a g
    exact ⟨b,fun _ => h⟩
  · exact ⟨default,fun h => (g h).elim⟩

end LIS.Full.Splitting
