module
public import LatticeInitialSegments.Dialogue
import Mathlib.Data.Fintype.Prod

/-! Computable choices for the split label and the three meet interpolants.
The searches are total on raw input codes, including inconsistent replies. -/
@[expose] public section
namespace LIS.Full.Dialogue

variable {A B : Type} [Primcodable A] [Primcodable B]

/-- Uniform search with a decidable promise. The output off the promise
is immaterial. This makes replay total even on a malformed history. -/
theorem choose_on [Inhabited B] {G : A → Prop} {R : A → B → Prop}
    (guard : Checks (@id ℕ) (fun _ x => G x))
    (test : Checks (@id ℕ) (fun _ (x : A × B) => R x.1 x.2))
    (ok : ∀ x, G x → ∃ b, R x b) :
    ∃ f : A → B, Computable f ∧ ∀ x, G x → R x (f x) := by
  obtain ⟨f,h,c⟩ := Checks.search (R := fun _ x b => G x → R x b)
    ((guard.comp Uniform.input.left).imp test) (by
      intro _ x
      by_cases g : G x
      · obtain ⟨b,hb⟩ := ok x g
        exact ⟨b,fun _ => hb⟩
      · exact ⟨default,fun h => (g h).elim⟩)
  exact ⟨f 0,h.compute 0,c 0⟩

variable {L : Type} [Lattice L] [BoundedOrder L] [Finite L] [Nontrivial L]
  {d : ℕ} (P : Code.Presentation L d)

abbrev MeetData (L : Type) := (L × L) × Word × Word × Word

def MeetReady (x : MeetData L) :=
  1 < x.2.1.length ∧ Tail P x.2.1.length 2 x.2.2.1 ∧ Tail P x.2.1.length 2 x.2.2.2 ∧
    P.unionTable.project (x.1.1 ⊓ x.1.2) x.2.2.1 =
      P.unionTable.project (x.1.1 ⊓ x.1.2) x.2.2.2

def Meets (x : MeetData L) (v : Vertices) :=
  Tail P x.2.1.length 1 v.1 ∧ Tail P x.2.1.length 1 v.2.1 ∧
  Tail P x.2.1.length 1 v.2.2 ∧
  P.unionTable.project x.1.1 x.2.2.1 = P.unionTable.project x.1.1 v.1 ∧
  P.unionTable.project x.1.2 v.1 = P.unionTable.project x.1.2 v.2.1 ∧
  P.unionTable.project x.1.1 v.2.1 = P.unionTable.project x.1.1 v.2.2 ∧
  P.unionTable.project x.1.2 v.2.2 = P.unionTable.project x.1.2 x.2.2.2

theorem meets_exists (x : MeetData L) (h : MeetReady P x) : ∃ v, Meets P x v := by
  rcases x with ⟨⟨k,m⟩,s,u,v⟩
  obtain ⟨b,hu,hv,eq⟩ := h
  change 1 < s.length at b
  obtain ⟨r,t,w,hr,ht,hw,e⟩ := P.stringMeet _ hu hv k m eq
  have stages : (fun i => s.length + i - 2 + 1) = (fun i => s.length + i - 1) := by
    funext i
    omega
  dsimp only at hr ht hw
  rw [stages] at hr ht hw
  exact ⟨(r,t,w),hr,ht,hw,e⟩

variable [Primcodable L] [Inhabited L]

omit [Lattice L] [BoundedOrder L] [Nontrivial L] in
theorem all_labels [Inhabited A] {R : A → L → Prop}
    (h : Checks (@id ℕ) (fun _ (z : A × L) => R z.1 z.2)) :
    Checks (@id ℕ) (fun _ a => ∀ l, R a l) := by
  let _ := Fintype.ofFinite L
  simpa using Checks.each (R := fun _ => R) (.constant (Finset.univ : Finset L).toList) h

omit [Inhabited L] in
theorem project_check {l : ℕ → A → L} {x : ℕ → A → Word}
    (hl : Uniform id l) (hx : Uniform id x) :
    Uniform id (fun i a => P.unionTable.project (l i a) (x i a)) :=
  Uniform.apply₂ (f := P.unionTable.project) (allProjects P) hl hx

omit [Inhabited L] in
theorem rel_check {l : ℕ → A → L} {x y : ℕ → A → ℕ}
    (hl : Uniform id l) (hx : Uniform id x) (hy : Uniform id y) :
    Checks id (fun i a => P.unionTable.rel (l i a) (x i a) (y i a)) := by
  have one : Computable (fun a : ℕ => [a]) :=
    (Primrec.list_cons.comp Primrec.id (.const [])).to_comp
  simpa [Table.project,Table.rep_eq] using
    Checks.eq (project_check P hl (Uniform.apply₁ one hx))
      (project_check P hl (Uniform.apply₁ one hy))

omit [Primcodable L] [Inhabited L] in
theorem tail_test {s x : ℕ → A → Word} {h : ℕ → A → ℕ}
    (hs : Uniform id s) (hh : Uniform id h) (hx : Uniform id x) :
    Checks id (fun i a => Tail P (s i a).length (h i a) (x i a)) :=
  (Query.tail_check P).comp ((hs.pair hh).pair hx)

omit [Inhabited L] [BoundedOrder L] [Nontrivial L] in
theorem inf_comp : Computable₂ (fun k m : L => k ⊓ m) := by
  let _ := Fintype.ofFinite L
  exact (Primrec.dom_finite (fun z : L × L => z.1 ⊓ z.2)).to_comp

omit [Inhabited L] [BoundedOrder L] [Nontrivial L] in
theorem le_check : Checks (@id ℕ) (fun _ (z : L × L) => z.1 ≤ z.2) := by
  classical
  let _ := Fintype.ofFinite L
  exact ⟨fun _ z => decide (z.1 ≤ z.2),
    .fixed (Primrec.dom_finite (fun z : L × L => decide (z.1 ≤ z.2))).to_comp,by simp⟩

theorem choose_label :
    ∃ f : ℕ × ℕ → L, Computable f ∧
      ∀ a b j, P.unionTable.rel j a b ↔ j ≤ f (a,b) := by
  have test : Checks (@id ℕ) (fun _ (p : (ℕ × ℕ) × L) =>
      ∀ j, P.unionTable.rel j p.1.1 p.1.2 ↔ j ≤ p.2) := by
    have x : Uniform (@id ℕ) (fun _ => @id (((ℕ × ℕ) × L) × L)) := .input
    have h := (rel_check P x.right x.left.left.left x.left.left.right).iff
      ((le_check (L := L)).comp (x.right.pair x.left.right))
    exact all_labels (L := L) (A := (ℕ × ℕ) × L)
      (R := fun p j => P.unionTable.rel j p.1.1 p.1.2 ↔ j ≤ p.2) h
  obtain ⟨f,c,ok⟩ := Checks.search (ix := @id ℕ) (A := ℕ × ℕ) (B := L)
    (R := fun _ p m => ∀ j, P.unionTable.rel j p.1 p.2 ↔ j ≤ m)
    test (fun _ p => P.unionTable.greatest_agreement p.1 p.2)
  exact ⟨f 0,c.compute 0,fun a b => ok 0 (a,b)⟩

local macro "meet_check" : tactic => `(tactic|
  with_reducible repeat' first
    | exact Uniform.input
    | exact Uniform.constant _
    | apply Uniform.left
    | apply Uniform.right
    | apply Checks.conj
    | apply Checks.eq
    | apply Checks.lt
    | apply tail_test
    | apply project_check
    | apply Uniform.apply₁ Computable.list_length
    | apply Uniform.apply₂ inf_comp)

omit [Inhabited L] in
theorem choose_meet :
    ∃ f : MeetData L → Vertices, Computable f ∧
      ∀ x, MeetReady P x → Meets P x (f x) := by
  apply choose_on _ _ (meets_exists P)
  · unfold MeetReady
    meet_check
  · unfold Meets
    meet_check

end LIS.Full.Dialogue
