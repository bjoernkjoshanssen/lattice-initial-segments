module
public import LatticeInitialSegments.PriorityTraversal

/-! Choose two legal first letters at the current node, uniformly in
the request. A noncomparison at this node suffices. It need not persist. -/
@[expose] public section
namespace LIS.Full.Splitting.Priority.Diag
open Guess Machine Cover Encodable
set_option synthInstance.maxSize 4096

abbrev Pair := Word × Word
abbrev Problem := Node × ℕ × Pair

def prior (o : Node) (n : ℕ) := o.take (Guess.request n).1

def Separates (o : Node) (n : ℕ) (a : Pair) :=
  a.1 ∈ (Switch.space o).level 1 ∧ a.2 ∈ (Switch.space o).level 1 ∧
    (Guess.active (o,o,n) →
      Split.πw o (Guess.request n).2.2.2 a.1 = Split.πw o (Guess.request n).2.2.2 a.2 ∧
      Split.πw o (Guess.request n).2.2.1 a.1 ≠ Split.πw o (Guess.request n).2.2.1 a.2)

theorem label_eq {o : Node} {x : Word} (h : Small o x) :
    Split.label o x = Stage.ofWord o x h := by
  apply Subtype.ext
  exact congrArg (sig o) (show Split.safe o x = x from ite_eq_left h)

theorem exists_pair (o : Node) (n : ℕ) : ∃ a, Separates o n a := by
  by_cases onDuty : Guess.active (o,o,n)
  · obtain ⟨ha,hb,fail⟩ := onDuty
    let a := Split.label o (Guess.request n).2.2.1
    let b := Split.label o (Guess.request n).2.2.2
    have ne : ¬ a ≤ b := by
      rw [show a = _ from label_eq ha,show b = _ from label_eq hb,Stage.le_iff]
      exact fail
    let P := table o
    obtain ⟨p,q,h,g⟩ := P.separates_stage 0 a b ne
    have legal (i : Fin (Code.size (P.seq 0))) : [i.val] ∈ (Switch.space o).level 1 := by
      apply ((Switch.space o).legal_iff [i.val]).mpr
      intro j hj
      have eq : j = 0 := by simpa using hj
      subst j
      exact i.isLt
    let f := P.intoUnion 0
    refine ⟨([p.val],[q.val]),legal _,legal _,fun _ => ⟨?_,?_⟩⟩
    · simpa [Split.πw,Table.project,Table.rep_eq] using! (f.exact_rel b p q).mpr h
    · simpa [Split.πw,Table.project,Table.rep_eq] using
        (show ¬ P.unionTable.rel a p.val q.val from fun e => g ((f.exact_rel a p q).mp e))
  exact ⟨([0],[0]),(Switch.space o).zero_mem 1,(Switch.space o).zero_mem 1,
    fun h => (onDuty h).elim⟩

structure Selector where
  pick : Node → ℕ → Pair
  comp : Computable₂ pick
  spec : ∀ o n, Separates o n (pick o n)

theorem selector : Nonempty Selector := by
  have check : Checks (@id Node) (fun o (x : ℕ × Pair) => Separates o x.1 x.2) := by
    have x : Uniform (@id Node) (fun _ => @id (ℕ × Pair)) := .input
    have q := (Uniform.apply₁ Guess.request_pr.to_comp x.left).right.right
    have o : Uniform (@id Node) (fun o (_ : ℕ × Pair) => o) := nodeU
    have lev := Switch.levels.comp (Uniform.constant (A := ℕ) (B := ℕ × Pair) 1)
    have a := Checks.member x.right.left lev
    have b := Checks.member x.right.right lev
    have guard := (Checks.fixed Guess.active_pr).comp (o.pair (o.pair x.left))
    have agree := Checks.eq (Uniform.apply₁ Split.project_comp ((o.pair q.right).pair x.right.left))
      (Uniform.apply₁ Split.project_comp ((o.pair q.right).pair x.right.right))
    have diff := Checks.eq (Uniform.apply₁ Split.project_comp ((o.pair q.left).pair x.right.left))
      (Uniform.apply₁ Split.project_comp ((o.pair q.left).pair x.right.right))
    exact a.conj (b.conj (guard.imp (agree.conj diff.neg)))
  obtain ⟨f,u,h⟩ := Checks.search (R := Separates) check exists_pair
  exact ⟨f,total u,h⟩

end LIS.Full.Splitting.Priority.Diag
