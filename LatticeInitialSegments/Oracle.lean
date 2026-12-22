module
public import Mathlib.Computability.TuringDegree
public import LatticeInitialSegments.Search

/-! Computable finite-prefix decoders give ordinary Turing reductions. -/
@[expose] public section
namespace LIS
open scoped Computability
open Encodable

abbrev Word := List ℕ
abbrev RealSeq := ℕ → ℕ

def initial (X : RealSeq) (n : ℕ) : Word := (List.range n).map X

@[simp] theorem initial_length (X : RealSeq) (n : ℕ) : (initial X n).length = n := by
  simp [initial]

@[simp] theorem initial_get (X : RealSeq) {n i : ℕ} (h : i < n) :
    (initial X n).getD i 0 = X i := by
  simp [initial,List.getD,h]

theorem initial_succ (X : RealSeq) (n : ℕ) :
    initial X (n+1) = initial X n ++ [X n] := by
  simp [initial,List.range_succ]

def oracle (X : RealSeq) : ℕ →. ℕ := fun i => Part.some (X i)

namespace Oracle
variable {X : RealSeq} {f g : ℕ → ℕ}

private theorem liftComp (hf : Computable f) : Nat.RecursiveIn {oracle X} (oracle f) :=
  RecursiveIn.iff_nat.mp hf.computableIn

private theorem comp (hf : Nat.RecursiveIn {oracle X} (oracle f))
    (hg : Nat.RecursiveIn {oracle X} (oracle g)) :
    Nat.RecursiveIn {oracle X} (oracle (fun x => f (g x))) :=
  (hf.comp hg).of_eq fun n => Part.bind_some (g n) (oracle f)

private theorem pair (hf : Nat.RecursiveIn {oracle X} (oracle f))
    (hg : Nat.RecursiveIn {oracle X} (oracle g)) :
    Nat.RecursiveIn {oracle X} (oracle (fun x => Nat.pair (f x) (g x))) :=
  (hf.pair hg).of_eq fun n => by
    simp only [oracle,Part.map_eq_map,Part.map_some]
    exact (pure_seq (f := Part) (Nat.pair (f n)) (Part.some (g n))).trans (Part.map_some _ _)

theorem prefix_recursive (X : RealSeq) :
    Nat.RecursiveIn {oracle X} (oracle fun n => encode (initial X n)) := by
  let push := fun z : ℕ => encode (((decode (α := Word) z.unpair.1).getD []) ++ [z.unpair.2])
  have cp : Computable push := Computable.encode_iff.mpr
    (Computable.list_concat.comp (Computable.option_getD
      (Primrec.decode.to_comp.comp Code.size_pr.to_comp) (.const [])) Code.bits_pr.to_comp)
  let step := fun z : ℕ => push (Nat.pair z.unpair.2.unpair.2 (X z.unpair.2.unpair.1))
  have ox : Nat.RecursiveIn {oracle X} (oracle X) := .oracle _ (by simp)
  have hs : Nat.RecursiveIn {oracle X} (oracle step) :=
    comp (liftComp cp) (pair (liftComp (Code.bits_pr.comp Code.bits_pr).to_comp)
      (comp ox (liftComp (Code.size_pr.comp Code.bits_pr).to_comp)))
  have hz : Nat.RecursiveIn {oracle X} (oracle fun _ => encode ([] : Word)) :=
    liftComp (.const _)
  have arg := liftComp (X := X) (Primrec₂.natPair.comp (.const 0) Primrec.id).to_comp
  refine ((hz.prec hs).comp arg).of_eq ?_
  intro n
  simp only [oracle,Part.bind_eq_bind,Part.bind_some, Nat.unpair_pair,id_eq]
  induction n with
  | zero => rfl
  | succ n ih =>
    simp only [ih]
    simp [step,push,initial_succ]

end Oracle

/-- The use function need not be a sharp bound. -/
structure Decoder where
  use : ℕ → ℕ
  read : ℕ → Word → ℕ
  use_comp : Computable use
  read_comp : Computable₂ read

def Decoder.computes (D : Decoder) (X Y : RealSeq) :=
  ∀ n, D.read n (initial X (D.use n)) = Y n

theorem Decoder.reduces {D : Decoder} {X Y : RealSeq} (h : D.computes X Y) :
    oracle Y ≤ᵀ oracle X := by
  let finish := fun z : ℕ => D.read z.unpair.1 ((decode (α := Word) z.unpair.2).getD [])
  have cf : Computable finish := D.read_comp.comp Code.size_pr.to_comp
    (Computable.option_getD (Primrec.decode.to_comp.comp Code.bits_pr.to_comp) (.const []))
  apply RecursiveIn.iff_nat.mpr
  refine (Oracle.comp (Oracle.liftComp cf) (Oracle.pair (Oracle.liftComp Computable.id)
    (Oracle.comp (Oracle.prefix_recursive X) (Oracle.liftComp D.use_comp)))).of_eq ?_
  intro n
  simp [oracle,finish,h n]

end LIS
