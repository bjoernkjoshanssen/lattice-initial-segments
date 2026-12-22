module
public import LatticeInitialSegments.SplitPrograms

/-! The finite tests are uniform on valid input descriptions and total
candidate programs. The outer search enforces totality separately. -/
@[expose] public section
namespace LIS.Guess.Split

theorem conflicts : Checks desc (fun i (z : Word × Word) => conflict i.1.Ψ z.1 z.2) := by
  let f := fun (i : Job) (z : Word × Word) y => i.1.Ψ.eval (y,z.1) ≠ none ∧
    i.1.Ψ.eval (y,z.2) ≠ none ∧ i.1.Ψ.eval (y,z.1) ≠ i.1.Ψ.eval (y,z.2)
  have inp : Uniform desc (fun _ => @id ((Word × Word) × ℕ)) := .input
  have a := evalU.comp (inp.right.pair inp.left.left)
  have b := evalU.comp (inp.right.pair inp.left.right)
  have g := Checks.any (R := f) (Uniform.apply₁ Primrec.list_range.to_comp
    (Uniform.apply₁ Computable.list_length (Uniform.input.left)))
    ((Checks.eq a (.constant none)).neg.conj
    ((Checks.eq b (.constant none)).neg.conj (Checks.eq a b).neg))
  obtain ⟨u,hu,e⟩ := g
  refine ⟨u,hu,fun i z => (e i z).trans ?_⟩
  constructor
  · rintro ⟨y,_,hy⟩
    exact ⟨y,hy⟩
  · rintro ⟨y,hy⟩
    refine ⟨y,List.mem_range.mpr ?_,hy⟩
    cases q : i.1.Ψ.eval (y,z.1) with
    | none => exact (hy.1 q).elim
    | some _ => exact i.1.Ψ.bound q

theorem isPrefix {A : Type} [Primcodable A] {x y : Job → A → Word}
    (h : Uniform desc x) (g : Uniform desc y) :
    Checks desc (fun i a => x i a <+: y i a) := by
  have t := Checks.eq h (Uniform.apply₂ Primrec.list_take.to_comp
    (Uniform.apply₁ Computable.list_length h) g)
  simpa only [List.prefix_iff_eq_take] using t

theorem checks : Checks desc test := by
  have z : Uniform desc (fun _ => @id (Challenge × ℕ)) := .input
  have n := z.left.left
  have x := z.left.right.left
  have y := z.left.right.right.left
  have j := z.left.right.right.right
  have a := answerU (B := Challenge × ℕ)
  have yes := Checks.eq a.left (.constant true)
  have no := Checks.eq a.left (.constant false)
  have u := nodeU.comp x
  have v := nodeU.comp y
  have l := Uniform.apply₁ Computable.list_length x
  have r := Uniform.apply₁ Computable.list_length y
  have p := Uniform.apply₁ Computable.list_length u
  have q := Uniform.apply₁ Computable.list_length v
  have g := compositeU.comp x
  have d := compositeU.comp y
  have m := (Checks.fixed (p := fun z : ℕ × ℕ => z.1 ≤ z.2) Primrec.nat_le).comp
    ((stageU.comp n).pair (stageU.comp (Uniform.apply₁ Computable.succ n)))
  have c := (Checks.fixed (p := fun z : ℕ × ℕ => z.1 ≤ z.2) Primrec.nat_le).comp
    (n.pair (stageU.comp z.right))
  have div := no.imp (Checks.eq (evalU.comp (a.right.left.pair g)) (.constant none))
  have conv := yes.imp ((Checks.lt n l).imp (Checks.eq (evalU.comp (n.pair g)) (.constant none)).neg)
  have order := (isPrefix u v).iff (isPrefix x y)
  have trans := (Checks.eq (projU j u) (projU j v)).iff (Checks.eq (projU j x) (projU j y))
  have split := yes.imp ((Checks.eq (projU a.right.right x) (projU a.right.right y)).iff
    (conflicts.comp (g.pair d)).neg)
  have same := (Checks.eq l r).imp ((Checks.eq p q).conj (trans.conj split))
  exact m.conj (c.conj ((legal x).imp ((oldLegal u).conj (div.conj
    (conv.conj ((legal y).imp (order.conj same)))))))

theorem search :
    ∃ s : ℕ →. ℕ, RecursiveIn {oracle tot} s ∧ ∀ i : Task,
      ∃ n ∈ s (Encodable.encode (input i)), ∃ (u : TotalProgram) (a : Answer),
        unpack n = (u.code,a) ∧ Ready (i,u,a) :=
  TotalProgram.search checks exists_ready

end LIS.Guess.Split
