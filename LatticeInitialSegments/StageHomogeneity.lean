module
public import LatticeInitialSegments.StageSelectors

/-! Homogeneity is checked on the actual finite alphabet of the source
coordinate, simultaneously for all the congruences at this node. -/
@[expose] public section
namespace LIS.Full.Splitting
open Guess Dialogue

local macro "homU_check" : tactic => `(tactic|
  with_reducible repeat' first
    | exact Uniform.input
    | exact Uniform.constant _
    | apply Uniform.left
    | apply Uniform.right
    | apply Checks.conj
    | apply Checks.imp
    | apply Checks.eq
    | apply Checks.lt
    | apply Checks.each
    | apply Splitting.all
    | apply rel
    | apply tailU
    | apply projectU
    | apply widthU
    | apply Uniform.apply₁ Primrec.list_range.to_comp
    | apply Uniform.apply₁ Computable.list_length
    | apply Uniform.apply₂ (Primrec.list_getD ([] : Word)).to_comp)

theorem preserves :
    Checks (@id Node) (fun o (x : Word × ℕ × ℕ × ArrayMap) =>
      Preserves (table o) x.1 x.2.1 x.2.2.1 x.2.2.2) := by
  unfold Preserves Dialogue.entry
  homU_check

theorem homogeneity :
    ∃ f, Uniform (@id Node) f ∧ ∀ o (x : HomData),
      HomReady (table o) x → Joins (table o) x (f o x) := by
  apply Splitting.choose (G := fun o => HomReady (table o))
    (R := fun o => Joins (table o)) _ _ (fun o => joins_exists (table o))
  · unfold HomReady
    homU_check
  · unfold Joins
    have x : Uniform (@id Node) (fun _ => @id (HomData × Maps)) := .input
    have n := Uniform.apply₁ Computable.list_length x.left.right.right.left
    have row := x.left.left.pair (x.left.right.left.left.pair n)
    have check (f : HomData × Maps → ArrayMap) (hf : Uniform (@id Node) (fun _ => f)) :=
      preserves.comp (row.left.pair (row.right.left.pair (row.right.right.pair hf)))
    refine (check _ x.right.left).conj ((check _ x.right.right.left).conj
      ((check _ x.right.right.right).conj ?_))
    unfold Dialogue.entry
    homU_check

/-- The three selectors are shared by all nodes and all replay histories. -/
structure Selectors where
  label : Node → ℕ × ℕ → ℕ
  meet : Node → MeetData ℕ → Vertices
  hom : Node → HomData → Maps
  label_comp : Uniform id label
  meet_comp : Uniform id meet
  hom_comp : Uniform id hom
  agreement : ∀ o p, Agreement o p (label o p)
  meets : ∀ o x, MeetReady (table o) (meetData o x) → Meets (table o) (meetData o x) (meet o x)
  joins : ∀ o x, HomReady (table o) x → Joins (table o) x (hom o x)

theorem selectors : Nonempty Selectors := by
  obtain ⟨l,hl,c⟩ := agreement
  obtain ⟨m,hm,d⟩ := interpolants
  obtain ⟨f,hf,e⟩ := homogeneity
  exact ⟨⟨l,m,f,hl,hm,hf,c,d,e⟩⟩

namespace Selectors
variable (S : Selectors) (o : Node)

noncomputable def choices : Choices (Stage o) where
  label p := element o (S.label o p)
  meet x := S.meet o ((num x.1.1,num x.1.2),x.2)
  hom := S.hom o

theorem correct : (S.choices o).Correct (table o) where
  label a b := (S.agreement o (a,b)).2
  meet x := by
    simpa only [choices,meetData,element_num,Prod.mk.eta] using
      S.meets o ((num x.1.1,num x.1.2),x.2)
  hom := S.joins o

theorem num_label (p : ℕ × ℕ) : num ((S.choices o).label p) = S.label o p :=
  (num_element _ _).trans (ite_eq_left (S.agreement o p).1)

end Selectors
end LIS.Full.Splitting
