module
public import LatticeInitialSegments.NumberedPlays

/-! One program for prescribed pairs at all nodes. Both interpolation
steps use the same node, including on a replay after a revision. -/
@[expose] public section
namespace LIS.Full.Splitting
open Guess Dialogue

variable {X A B : Type} [Primcodable X] [Primcodable A] [Primcodable B]

theorem uniform {f : Node → X → A} (h : Computable (fun z : Node × X => f z.1 z.2)) :
    Uniform id f := ⟨_,h.partrec,fun _ _ => rfl⟩

abbrev Plays {X A : Type} [Primcodable X] [Primcodable A] (f : Node → X → Play ℕ A) :=
  Uniform id (fun o (t : X × List ℕ) => f o t.1 t.2)

theorem plays {f : Node → X → Play ℕ A}
    (c : Computable₂ (fun z : Node × X => f z.1 z.2)) : Plays f :=
  uniform (c.comp (Computable.fst.pair (.comp .fst .snd)) (.comp .snd .snd))

theorem continueU {f : Node → X → B → Play ℕ A}
    (c : Plays (fun o (z : X × B) => f o z.1 z.2)) :
    Computable₂ (fun z : (Node × X) × B => f z.1.1 z.1.2 z.2) := by
  have d : Computable (fun z : ((Node × X) × B) × List ℕ =>
      (z.1.1.1,((z.1.1.2,z.1.2),z.2))) :=
    (Computable.fst.comp (.comp .fst .fst)).pair
      (((Computable.snd.comp (.comp .fst .fst)).pair (.comp .snd .fst)).pair .snd)
  exact (total c).comp d

theorem askU [Inhabited B] {cmd : Node → X → Command ℕ A}
    {next : Node → X → B → Play ℕ A}
    (c : Uniform id cmd) (n : Plays (fun o (z : X × B) => next o z.1 z.2)) :
    Plays (fun o x => ask (cmd o x) (next o x)) := by
  apply plays
  exact ask_comp (X := Node × X) (next := fun z => next z.1 z.2) (total c) (continueU n)

theorem middleU {d z : Node → X → ℕ} {v : Node → X → Vertices}
    {go : Node → X → Interior → Play ℕ A}
    (hd : Uniform id d) (hz : Uniform id z) (hv : Uniform id v)
    (c : Plays (fun o (t : X × Interior) => go o t.1 t.2)) :
    Plays (fun o x => middle (d o x) (z o x) (v o x) (go o x)) := by
  apply plays
  exact middle_comp (X := Node × X) (go := fun t => go t.1 t.2)
    (total hd) (total hz) (total hv) (continueU c)

namespace Selectors
open Choices
variable (S : Selectors)

theorem transportU :
    Plays (fun o (x : Stems × Link) => (S.raw o).transport x.1 x.2) := by
  have x : Uniform (@id Node) (fun _ => @id (Stems × Link)) := .input
  have f := S.hom_comp.comp (Uniform.apply₂ homInput_pr.to_comp x.left x.right)
  have v := Uniform.apply₁ vertices_pr.to_comp (x.pair f)
  have p : Uniform (@id Node) (fun _ => @id (((Stems × Link) × Interior) × List ℕ)) := .input
  have sel := Uniform.apply₁ select_pr.to_comp
    (p.left.left.right.pair ((f.comp p.left.left).pair p.left.right))
  have out := Uniform.apply₁ (done_pr (L := ℕ)).to_comp sel
  exact middleU (go := fun o (t : Stems × Link) a _ =>
    done (select t.2 (S.hom o (homInput t.1 t.2)) a)) (Uniform.constant 0) x.right.left v out

theorem resumeU :
    Plays (fun o (t : AfterMeet) => (S.raw o).resume t.1.1 t.1.2.1 t.1.2.2 t.2) := by
  have x : Uniform (@id Node) (fun _ => @id (AfterMeet × List ℕ)) := .input
  have l := Uniform.apply₁ link_pr.to_comp (x.left.left.right.left.pair
    (x.left.left.right.right.pair x.left.right))
  have ok := S.transportU.comp ((x.left.left.left.pair l).pair x.right)
  have test := consistent_pr.decide.to_comp.comp (Computable.snd (α := Node))
  apply uniform
  refine (Computable.cond test (total ok) (.const none)).of_eq ?_
  rintro ⟨o,t⟩
  by_cases a : consistent t.1.1.2.1 t.1.2 <;> simp [Choices.resume,a]

theorem interpolateU :
    Plays (fun o (t : (ℕ × Job ℕ) × Query.Pair) => (S.raw o).interpolate t.1.1 t.1.2 t.2) := by
  let T := (ℕ × Job ℕ) × Query.Pair
  have t : Uniform (@id Node) (fun _ => @id T) := .input
  have b := S.meet_comp.comp (Uniform.apply₁ meetInput_pr.to_comp t)
  have w := t.left.right.right
  have append := fun {u : Node → T → Word} (h : Uniform id u) =>
    Uniform.apply₂ Computable.list_append w.left.left h
  have v := (append b.left).pair ((append b.right.left).pair (append b.right.right))
  have arg := w.pair (t.right.pair b)
  have x : Uniform (@id Node) (fun _ => @id ((T × Interior) × List ℕ)) := .input
  have next := S.resumeU.comp (((arg.comp x.left.left).pair x.left.right).pair x.right)
  exact middleU (go := fun o (t : T) => (S.raw o).resume t.1.2.2 t.2
    (S.meet o (meetInput t.1.1 t.1.2 t.2))) (Uniform.constant 1) t.right.left v next

theorem playU : Plays S.play := by
  have x : Uniform (@id Node) (fun _ => @id (Job ℕ)) := .input
  have m := S.label_comp.comp x.right.right.right
  have cmd := Uniform.apply₂ (split_pr (A := Patch)).to_comp x.right.left.left (meetU x.left m)
  have y : Uniform (@id Node) (fun _ => @id ((Job ℕ × Query.Pair) × List ℕ)) := .input
  have cont := S.interpolateU.comp
    ((((m.comp y.left.left).pair y.left.left).pair y.left.right).pair y.right)
  exact askU (next := fun o (x : Job ℕ) => (S.raw o).interpolate (S.label o x.2.2.2) x) cmd cont

end Selectors
end LIS.Full.Splitting
