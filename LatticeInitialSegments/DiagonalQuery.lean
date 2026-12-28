module
public import LatticeInitialSegments.DiagonalLetters

/-! One monitored question looks for a correct answer on the left
cone at a coordinate distinguishing the two first images. A positive
reply supplies the common suffix to use on the right. -/
@[expose] public section
namespace LIS.Full.Splitting.Priority.Diag
open Guess Machine Cover Encodable
set_option synthInstance.maxSize 4096

theorem prior_pr : Primrec₂ prior :=
  Primrec.list_take.comp (.comp .fst (Guess.request_pr.comp .snd)) .fst

def TestAt (d : Problem) (l : List Rows) (a : Query.Answer) :=
  let u := d.2.2.1
  let v := d.2.2.2
  let w := u ++ a.1
  let y := a.2.1
  let o := prior d.1 d.2.1
  let q := Guess.request d.2.1
  let val := (Split.πw o q.2.2.1 (read l u)).getD y 0
  (Switch.space d.1).Legal w ∧ w.length < l.length ∧ y < (read l u).length ∧
    val ≠ (Split.πw o q.2.2.1 (read l v)).getD y 0 ∧
    (FiniteUse.numbered q.2.1).eval (y,Split.πw o q.2.2.2 (read l w)) = some val

theorem test_code : ∃ c, Query.Accepts c TestAt := by
  apply Query.compile
  let A := Problem × List Rows × Query.Answer
  have x : Uniform (@id ℕ) (fun _ => @id A) := .input
  have o := x.left.left
  have n := x.left.right.left
  have l := x.right.left
  have u := x.left.right.right.left
  have v := x.left.right.right.right
  have w := Uniform.apply₂ Computable.list_append u x.right.right.left
  have y := x.right.right.right.left
  have q := Uniform.apply₁ Guess.request_pr.to_comp n
  have old := Uniform.apply₂ prior_pr.to_comp o n
  have proj := old.pair q.right.right.left
  have level := Uniform.apply₂ Switch.levels_comp o (Uniform.apply₁ Computable.list_length w)
  have first := Uniform.apply₂ read_pr.to_comp l u
  have second := Uniform.apply₂ read_pr.to_comp l v
  have i := Uniform.apply₂ (Primrec.list_getD 0).to_comp
    (Uniform.apply₁ Split.project_comp (proj.pair first)) y
  have j := Uniform.apply₂ (Primrec.list_getD 0).to_comp
    (Uniform.apply₁ Split.project_comp (proj.pair second)) y
  have input := Uniform.apply₁ Split.project_comp ((old.pair q.right.right.right).pair
    (Uniform.apply₂ read_pr.to_comp l w))
  have value := Uniform.apply₁ FiniteUse.numbered_pr.to_comp (q.right.left.pair (y.pair input))
  have len := Checks.lt (Uniform.apply₁ Computable.list_length w)
    (Uniform.apply₁ Computable.list_length l)
  exact (Checks.member w level).conj (len.conj
    ((Checks.lt y (Uniform.apply₁ Computable.list_length first)).conj
      ((Checks.eq i j).neg.conj (Checks.eq value (Uniform.apply₁ Primrec.option_some.to_comp i)))))

/-- A true reply cites the finite snapshot. A permanent negative reply
ranges over the complete publication log, including subsequent stages. -/
def Chosen (m : RowLog) (d : Problem) (x : Word) :=
  (x = d.2.2.1 ∧ ¬ Query.Found TestAt m.rows d) ∨
  ∃ t l a, l <+: m.rows t ∧ TestAt d l a ∧ x = d.2.2.2 ++ a.1

theorem Chosen.legal {m : RowLog} {o : Node} {n : ℕ} {a : Pair} {x : Word}
    (h : Chosen m (o,n,a) x) (ok : Separates o n a) :
    (Switch.space o).Legal x ∧ [] ≠ x := by
  have l := (Switch.space o).length_of_mem ok.1
  have r := (Switch.space o).length_of_mem ok.2.1
  rcases h with ⟨rfl,_⟩|⟨_,_,w,_,found,rfl⟩
  · exact ⟨(Switch.space o).legal_of_mem ok.1,fun eq => by change [] = a.1 at eq; simp [← eq] at l⟩
  · refine ⟨(Switch.space o).replace_stem found.1 ((Switch.space o).legal_of_mem ok.2.1)
      (l.trans r.symm),?_⟩
    change [] ≠ a.2 ++ w.1
    intro h
    have size := congrArg List.length h
    simp [r] at size
    omega

end LIS.Full.Splitting.Priority.Diag
