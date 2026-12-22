module
public import LatticeInitialSegments.SplitExistence

/-! Programs for all ingredients of the certificate, with the guess and
both tree descriptions varying. -/
@[expose] public section
namespace LIS
open Encodable

theorem Uniform.param {I : Type*} {P A B : Type} [Primcodable P] [Primcodable A]
    [Primcodable B] {ix : I → P} {f : P → B} (h : Computable f) :
    Uniform ix (fun i (_ : A) => f (ix i)) :=
  ⟨_,(h.comp Computable.fst).partrec,fun _ _ => rfl⟩

theorem Uniform.levels {I : Type*} {P : Type} [Primcodable P] {ix : I → P}
    {w : I → ℕ → ℕ} (h : Uniform ix w) :
    Uniform ix (fun i (n : ℕ) => Nat.rec (motive := fun _ => List Word) ([[]] : List Word)
      (fun k xs => Space.expand (w i k) xs) n) := by
  have u : Uniform ix (fun _ => @id (ℕ × ℕ × List Word)) := .input
  have g := Uniform.iterate (f := fun _ (_ : ℕ) => [[]])
    (step := fun i _ n xs => Space.expand (w i n) xs)
    (Uniform.constant _) (Uniform.apply₂ Space.expand_pr.to_comp
      (h.comp u.right.left) u.right.right)
  exact g.comp (Uniform.input.pair Uniform.input)

namespace Guess.Split
open scoped Classical

theorem safe_pr : Primrec₂ safe :=
  Primrec.ite (smallPR .fst .snd) .snd (.const [])

theorem project_comp : Computable (fun z : (Node × Word) × Word => πw z.1.1 z.1.2 z.2) := by
  obtain ⟨f,hf,t⟩ := Label.compile
  have h : Uniform (@id (Node × Word)) (fun i => πw i.1 i.2) :=
    .fromIndex (hf.comp (Primrec.fst.pair safe_pr)).to_comp
      (fun i => t ⟨i.1,_,safe_small i.1 i.2⟩)
  obtain ⟨_,g,e⟩ := h
  exact g.of_eq_tot (fun z => Part.eq_some_iff.mp (e z.1 z.2))

theorem width_comp : Computable (fun z : Node × ℕ =>
    Code.size ((table z.1).seq z.2)) := by
  have u : Computable (fun z : Node × ℕ => (table z.1).seq z.2) :=
    (Code.run_partrec.comp (Guess.recursiveDiagram.1.comp Computable.fst)
      Computable.snd).of_eq_tot (fun z => (table z.1).seq_mem z.2)
  exact Code.size_pr.to_comp.comp u

theorem runU : Uniform desc (fun i => i.2.1.run) :=
  .fromIndex (.comp .fst .snd) (fun i => i.2.1.correct)

theorem stageU : Uniform desc (fun i => stage i.2.1) :=
  Uniform.apply₁ Code.size_pr.to_comp runU

theorem nodeU : Uniform desc (fun i => node i.2.1) :=
  Uniform.apply₁ (unpack_pr.comp Code.bits_pr).to_comp (runU.comp (.fixed Computable.encode))

theorem guessU {B : Type} [Primcodable B] :
    Uniform desc (fun i (_ : B) => i.1.E.o) := .param (.comp .fst .fst)

theorem answerU {B : Type} [Primcodable B] :
    Uniform desc (fun i (_ : B) => i.2.2) := .param (.comp .snd .snd)

theorem widthU : Uniform desc (fun i => (src i).width) :=
  by
  have t := Uniform.apply₁ width_comp ((guessU (B := ℕ)).pair stageU)
  exact t

theorem oldWidthU : Uniform desc (fun i => i.1.E.src.width) :=
  .fromIndex (.comp .fst (.comp .snd .fst)) (fun i => i.1.width)

theorem oldNodeU : Uniform desc (fun i => i.1.E.tree.node) :=
  .fromIndex (.comp .fst (.comp .snd (.comp .snd .fst))) (fun i => i.1.nodes)

theorem evalU : Uniform desc (fun i => i.1.Ψ.eval) := by
  obtain ⟨_,h,t⟩ := FiniteUse.compile
  exact .fromIndex (h.comp (Primrec.fst.comp (.comp .snd (.comp .snd
    (.comp .snd .fst))))).to_comp (fun _ => t _)

theorem compositeU : Uniform desc (fun i x => i.1.E.tree.node (node i.2.1 x)) :=
  oldNodeU.comp nodeU

variable {A : Type} [Primcodable A] {x y : Job → A → Word}

theorem projU (h : Uniform desc x) (g : Uniform desc y) :
    Uniform desc (fun i a => πw i.1.E.o (x i a) (y i a)) :=
  by
  have t := Uniform.apply₁ project_comp (((guessU (B := A)).pair h).pair g)
  exact t

theorem legal (h : Uniform desc x) : Checks desc (fun i a => (src i).Legal (x i a)) :=
  Checks.member h (widthU.levels.comp (Uniform.apply₁ Computable.list_length h))

theorem oldLegal (h : Uniform desc x) : Checks desc (fun i a => i.1.E.src.Legal (x i a)) :=
  Checks.member h (oldWidthU.levels.comp (Uniform.apply₁ Computable.list_length h))

end Guess.Split
end LIS
