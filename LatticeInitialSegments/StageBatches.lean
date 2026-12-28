module
public import LatticeInitialSegments.StagePlayProgram

/-! Prepare and replay an entire tentative level from a node and a saved
request. The same program handles any requested height or history. -/
@[expose] public section
namespace LIS.Full.Splitting
open Guess Dialogue

theorem copyU : Uniform (@id Node) (fun o => copyRow (table o)) := by
  have x : Uniform (@id Node) (fun _ => @id (List Rows × Word)) := .input
  have l := Switch.levels.comp (Uniform.apply₁ Computable.list_length
    (Uniform.input (A := List Rows)))
  exact l.mapWith (f := fun _ => copyEntry) (Uniform.apply₂ copyEntry_pr.to_comp x.left x.right)

theorem fillU : Uniform (@id Node) (fun o (z : List Rows × ℕ) => fill (table o) z.1 z.2) := by
  have x : Uniform (@id Node) (fun _ => @id (List Rows × ℕ × List Rows)) := .input
  exact Uniform.iterate (step := fun o _ _ r => r ++ [copyRow (table o) r])
    Uniform.input (Uniform.apply₂ Computable.list_concat x.right.right (copyU.comp x.right.right))

theorem tasksU : Uniform (@id Node) (fun o (t : ℕ × Word × ℕ) =>
    tasks (table o) t.1 t.2.1 (element o t.2.2)) := by
  let T := ℕ × Word × ℕ
  have t : Uniform (@id Node) (fun _ => @id T) := .input
  have x : Uniform (@id Node) (fun _ => @id (T × Word)) := .input
  have vals := (Switch.levels.comp t.left).mapWith
    (f := fun o (z : T) => tag (table o) (element o z.2.2))
    (x.right.pair (projectU x.left.right.right x.right))
  have collect : Primrec (fun z : Word × List (Tagged × Tagged) => z.2.filterMap (pick z.1)) :=
    Primrec.listFilterMap (g := fun z : Word × List (Tagged × Tagged) => pick z.1) .snd
      (pick_pr.comp (.comp .fst .fst) .snd)
  exact Uniform.apply₁ collect.to_comp (t.right.left.pair (Uniform.apply₁ square_pr.to_comp vals))

variable {o : Node}

noncomputable def request (a : Request (Stage o)) : Request ℕ :=
  (a.1,a.2.1,a.2.2.1,num a.2.2.2)

attribute [local instance] coding

theorem request_pr (o : Node) : Primrec (request (o := o)) := by
  exact Primrec.fst.pair ((Primrec.fst.comp .snd).pair
    ((Primrec.fst.comp (.comp .snd .snd)).pair (Primrec.encode.comp (.comp .snd (.comp .snd .snd)))))

namespace Selectors
variable (S : Selectors)

theorem advanceU : Uniform (@id Node) (fun o (t : ℕ × Buffer ℕ × Task) =>
    advance (S.play o) t.1 t.2.1 t.2.2) := by
  have t : Uniform (@id Node) (fun _ => @id (ℕ × Buffer ℕ × Task)) := .input
  have a := t.right.left.left
  have h := t.right.left.right
  have u := t.right.right
  have j := Uniform.apply₁ job_pr.to_comp (t.left.pair
    ((Uniform.apply₁ current_pr.to_comp a).pair u))
  have call := S.playU.comp (j.pair (Uniform.apply₂ Primrec.list_take.to_comp (.constant 7) h))
  have result := Uniform.apply₁ combine_pr.to_comp (a.pair (u.right.pair call))
  exact result.pair (Uniform.apply₂ Primrec.list_drop.to_comp (.constant 7) h)

theorem loopU : Plays (fun o (x : ℕ × List Task × Rows) => loop (S.play o) x.1 x.2.1 x.2.2) := by
  let T := Node × (ℕ × List Task × Rows) × List ℕ
  have jobs : Computable (fun t : T => t.2.1.2.1) := .comp .fst (.comp .snd (.comp .fst .snd))
  have k : Computable (fun t : T => t.2.1.1) := .comp .fst (.comp .fst .snd)
  have r : Computable (fun t : T => t.2.1.2.2) := .comp .snd (.comp .snd (.comp .fst .snd))
  have a := ((done_pr (L := ℕ)).to_comp.comp r).pair (Computable.snd.comp .snd)
  have step := (total S.advanceU).comp ((Computable.fst.comp .fst).pair
    ((k.comp Computable.fst).pair Computable.snd))
  have go := fold_comp (b := fun t : T => fun z : Buffer ℕ × Task =>
    advance (S.play t.1) t.2.1.1 z.1 z.2) jobs a step
  exact uniform (Computable.fst.comp go)

noncomputable def batch (o : Node) (r : Request ℕ) : Play ℕ (List Rows) :=
  let l := fill (table o) r.1 (height r - r.1.length)
  let todo := tasks (table o) (height r) r.2.1 (element o r.2.2.2)
  fun hist => finish l (loop (S.play o) r.2.2.2 todo (copyRow (table o) l) hist)

theorem batchU : Plays S.batch := by
  have x : Uniform (@id Node) (fun _ => @id (Request ℕ × List ℕ)) := .input
  have k := x.left.right.right.right
  have len := Uniform.apply₁ Computable.list_length x.left.left
  have H := Uniform.apply₂ Primrec.nat_max.to_comp len x.left.right.right.left
  have l := fillU.comp (x.left.left.pair (Uniform.apply₂ Primrec.nat_sub.to_comp H len))
  have todo := tasksU.comp (H.pair (x.left.right.left.pair k))
  have run := S.loopU.comp ((k.pair (todo.pair (copyU.comp l))).pair x.right)
  exact Uniform.apply₂ finish_pr.to_comp l run

theorem batch_eq (a : Request (Stage o)) (h : List ℕ) :
    S.batch o (request a) h = numbered (extend (table o) (S.choices o).run a h) := by
  simp only [batch,request,height,element_num,S.loop_eq,extend,finish,numbered_relay,numbered_done]

end Selectors
end LIS.Full.Splitting
