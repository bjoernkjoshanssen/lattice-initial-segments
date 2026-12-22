module
public import LatticeInitialSegments.AvoidanceCompiler

/-! Unbounded but terminating searches relative to a total oracle. The
construction need never know when a requirement is acting for the last time. -/
@[expose] public section
namespace LIS
open Encodable
open scoped Computability

namespace Oracle
variable {X Y : RealSeq}

/-- Look at stage s on input i until the computable test on the s-th
oracle response gives an answer. -/
theorem waitFor (test : ℕ × ℕ → Option ℕ) (c : Computable test)
    (total : ∀ i, ∃ s, test (i,X s) = some (Y i))
    (sound : ∀ i s a, test (i,X s) = some a → a = Y i) :
    oracle Y ≤ᵀ oracle X := by
  let flag := fun z : ℕ => bif (test z.unpair).isSome then 0 else 1
  have cf : Computable flag := Computable.cond
    (Primrec.option_isSome.to_comp.comp (c.comp Primrec.unpair.to_comp)) (.const 0) (.const 1)
  let read := fun z : ℕ => (test z.unpair).getD 0
  have cr : Computable read := Computable.option_getD (c.comp Primrec.unpair.to_comp) (.const 0)
  have x : Nat.RecursiveIn {oracle X} (oracle X) := .oracle _ (by simp)
  let arg := fun z : ℕ => Nat.pair z.unpair.1 (X z.unpair.2)
  have r : Nat.RecursiveIn {oracle X} (oracle arg) :=
    pair (liftComp Code.size_pr.to_comp) (comp x (liftComp Code.bits_pr.to_comp))
  apply RecursiveIn.iff_nat.mpr
  refine ((comp (liftComp cr) r).comp
    ((liftComp Computable.id).pair (comp (liftComp cf) r).rfind)).of_eq ?_
  intro i
  let p := fun s => Part.map (fun m : ℕ => decide (m = 0))
    (oracle (fun z => flag (arg z)) (Nat.pair i s))
  obtain ⟨s,hs⟩ := total i
  have d : (Nat.rfind p).Dom := by
    apply Nat.rfind_dom.mpr
    exact ⟨s,by simp [p,oracle,flag,arg,hs],fun _ => trivial⟩
  obtain ⟨n,hn⟩ := Part.dom_iff_mem.mp d
  have ok := Nat.rfind_spec hn
  cases e : test (i,X n) with
  | none => simp [p,oracle,flag,arg,e] at ok
  | some a =>
    have u := sound i n a e
    change (Nat.pair <$> oracle id i <*> Nat.rfind p).bind (fun z => Part.some (read (arg z))) = _
    rw [Part.eq_some_iff.mpr hn]
    simp only [oracle,id_eq,Part.map_eq_map,Part.map_some]
    have eq := (pure_seq (f := Part) (Nat.pair i) (Part.some n)).trans (Part.map_some _ _)
    rw [Part.pure_eq_some] at eq
    rw [eq,Part.bind_some]
    simp [read,arg,e,u]

end Oracle

theorem Functional.Computes.reduces {Ψ : Functional} {X Y : RealSeq} (h : Ψ.Computes X Y) :
    oracle Y ≤ᵀ oracle X := by
  let test := fun z : ℕ × ℕ => Ψ.eval (z.1,unpack z.2)
  have c : Computable test := Ψ.comp.comp (Computable.fst.pair (unpack_pr.to_comp.comp .snd))
  have r : oracle (fun n => encode (initial X n)) ≤ᵀ oracle X :=
    RecursiveIn.iff_nat.mpr (Oracle.prefix_recursive X)
  apply TuringReducible.trans _ r
  apply Oracle.waitFor test c
  · intro i; simpa only [test,unpack_encode] using h i
  · intro i s a e
    exact Functional.unique h (n := s) (by simpa only [test,unpack_encode] using e)

theorem numbered_iff (X Y : RealSeq) :
    oracle Y ≤ᵀ oracle X ↔ ∃ e, (FiniteUse.numbered e).Computes X Y :=
  ⟨FiniteUse.represents,fun ⟨_,h⟩ => h.reduces⟩

namespace Guess.Trace
variable {R : Test} {req : Requirement} (H : Trace R req)

theorem read_limit : oracle H.g ≤ᵀ oracle (fun s => encode (H.word s)) := by
  let test := fun z : ℕ × ℕ => (unpack (A := Word) z.2)[z.1]?
  apply Oracle.waitFor test (Primrec.list_getElem?.to_comp.comp (unpack_pr.to_comp.comp .snd) .fst)
  · intro i
    refine ⟨H.last i+1,?_⟩
    simp only [test,unpack_encode,List.getElem?_eq_getElem (H.unbounded i),g,
      List.getD_eq_getElem?_getD,Option.getD_some]
  · intro i s a e
    simp only [test,unpack_encode] at e
    rw [← H.initial_g s] at e
    obtain ⟨l,eq⟩ := List.getElem?_eq_some_iff.mp e
    simpa [initial] using eq.symm

theorem strict_of_roots {X : RealSeq}
    (inc : ∀ w E F, req w E F → requirements halts FiniteUse.numbered w E F)
    (low : oracle halts ≤ᵀ oracle X)
    (bound : oracle (fun s => encode (H.word s)) ≤ᵀ oracle X) :
    degree H.g < degree X := by
  apply lt_of_le_not_ge ((degree_le _ _).mpr (H.read_limit.trans bound))
  exact fun l => H.avoids_degree inc (((degree_le _ _).mpr low).trans l)

end Guess.Trace
end LIS
