module
public import LatticeInitialSegments.Alternatives

/-! Proposition 3.16, including a single oracle program returning the
case, the restriction, and indices for all applicable trees and schedules. -/
@[expose] public section
namespace LIS
open Encodable Code.Presentation
open scoped Computability

private theorem postprocess {A B C : Type} [Primcodable A] [Primcodable B] [Primcodable C]
    [Inhabited A] [Inhabited B] {s : ℕ →. ℕ} (hs : RecursiveIn {oracle tot} s)
    {f : A × B → C} (hf : Primrec f) :
    ∃ g : ℕ →. ℕ, RecursiveIn {oracle tot} g ∧
      ∀ (a : A) n, n ∈ s (encode a) → encode (f (a,unpack n)) ∈ g (encode a) := by
  let finish := fun n : ℕ => encode (f (unpack n.unpair.1,unpack n.unpair.2))
  have p : Primrec finish := Primrec.encode.comp (hf.comp
    ((unpack_pr.comp Code.size_pr).pair (unpack_pr.comp Code.bits_pr)))
  have a : Nat.RecursiveIn {oracle tot} (oracle id) := RecursiveIn.iff_nat.mp Primrec.id.computableIn
  have b : Nat.RecursiveIn {oracle tot} (oracle finish) := RecursiveIn.iff_nat.mp p.computableIn
  refine ⟨_,RecursiveIn.iff_nat.mpr (b.comp (a.pair (RecursiveIn.iff_nat.mp hs))),?_⟩
  intro x n hn
  apply Part.eq_some_iff.mp
  rw [Part.eq_some_iff.mpr hn]
  have e : finish (Nat.pair (encode x) n) = encode (f (x,unpack n)) := by simp [finish]
  rw [← e]
  have pair := (pure_seq (f := Part) (Nat.pair (encode x)) (Part.some n)).trans (Part.map_some _ _)
  simp only [oracle,id_eq,Part.map_eq_map,Part.map_some]
  rw [Part.pure_eq_some] at pair
  exact (congrArg (fun p : Part ℕ => p.bind (oracle finish)) pair).trans (Part.bind_some _ _)

variable {L M : Type} [Lattice L] [BoundedOrder L] [Finite L] [Nontrivial L]
  [Lattice M] [BoundedOrder M] {d : ℕ} {P : Code.Presentation L d} {c : Schedule}
  {D : Space M} {φ : Map M L}

namespace RestrictionTask
local notation "Task" => RestrictionTask P c D φ

/-- Answer, restriction schedule, restriction nodes, then (in the true
case) the new schedule, splitting nodes and composite nodes. -/
abbrev Output (L : Type) := Answer L × Program × Program × Program × Program × Program

def Realizes (i : Task) (o : Output L) :=
  let a := o.1
  let r := a.1.2.1
  let b := c.after r.1.length r.2
  ∃ U : Tree (P.alphabet b) D φ, P.Refines i.T U ∧
    Index o.2.1 b.stage ∧ Index o.2.2.1 U.node ∧
    (a.1.1 = false → ∀ X, U.Branch X → ∀ n, i.Ψ.eval (a.1.2.2,initial X n) = none) ∧
    (a.1.1 = true → ∃ (s : Schedule) (V : Tree (P.alphabet s) (P.alphabet b) (Map.ident L)),
      Index o.2.2.2.1 s.stage ∧ Index o.2.2.2.2.1 V.node ∧ Index o.2.2.2.2.2 (U.comp V).node ∧
      (U.comp V).Splitting i.Ψ a.2 ∧
      ∀ G, (P.alphabet s).Path G → ∃ Y, i.Ψ.Computes ((U.comp V).image G) Y ∧
        oracle Y ≡ᵀ oracle (P.unionTable.proj a.2 G))

theorem afterIndex (c : Schedule) :
    ∃ code : Cut → Program, Primrec code ∧ ∀ r, Index (code r) (c.after r.1.length r.2).stage := by
  have h : Uniform (@id Cut) (fun r => (c.after r.1.length r.2).stage) := by
    have f : Computable (fun z : Cut × ℕ => c.stage (z.1.1.length + z.2) - z.1.2) :=
      Primrec.nat_sub.to_comp.comp (c.comp.comp (Primrec.nat_add.to_comp.comp
        (Computable.list_length.comp (.comp .fst .fst)) .snd)) (.comp .snd .fst)
    exact ⟨_,f.partrec,fun _ _ => rfl⟩
  exact h.compile

variable [Primcodable L] [Inhabited L]

theorem compileAlternative :
    ∃ f : (Program × Program) × Answer L → Output L, Primrec f ∧
      ∀ (i : Task) a, Ready i a → Realizes i (f (i.ix,a)) := by
  obtain ⟨sch,hs,es⟩ := afterIndex c
  obtain ⟨node,hn,en⟩ := restrictionIndex (P := P) (c := c) (D := D) (φ := φ)
  obtain ⟨prog,hp,ep⟩ := Plan.programs (P := P) (c := c) (D := D) (φ := φ)
  have cut : Primrec (fun z : (Program × Program) × Answer L => z.2.1.2.1) :=
    .comp .fst (.comp .snd (.comp .fst .snd))
  refine ⟨_,Primrec.snd.pair ((hs.comp cut).pair ((hn.comp (Primrec.fst.pair cut)).pair
    (hp.comp (Primrec.fst.pair (cut.pair (.comp .snd .snd)))))),?_⟩
  intro i a h
  let r := a.1.2.1
  have hr : (P.alphabet c).Legal r.1 := by
    cases flag : a.1.1 with
    | false => exact (h.1.2 flag).1
    | true => exact (h.2 flag).2.1
  refine ⟨subtree i.T r hr,restricts i.T _ hr r.2,es r,en i r hr,?_,?_⟩
  · intro flag X hx n
    exact divergence_on_branches i.T i.Ψ hr (h.1.2 flag).2 hx n
  · intro flag
    obtain ⟨pos,_,st,mem⟩ := h.2 flag
    let plan : Plan P c D φ := ⟨i,r,hr,a.2,pos,hereditary_total (h.1.1.mp flag) hr,st,
      fun j => (mem j).symm.trans (mem_upper j a.2)⟩
    obtain ⟨e,g,w⟩ := ep plan
    exact ⟨plan.schedule,plan.splittingTree,e,g,w,plan.lemma315,
      fun _ hg => plan.lemma315.lemma314 hg⟩

theorem uniform316 :
    ∃ g : ℕ →. ℕ, RecursiveIn {oracle tot} g ∧
      ∀ i : Task, ∃ o, encode o ∈ g (encode i.ix) ∧ Realizes i o := by
  obtain ⟨s,hs,e⟩ := selectAlternative (P := P) (c := c) (D := D) (φ := φ)
  obtain ⟨f,hf,correct⟩ := compileAlternative (P := P) (c := c) (D := D) (φ := φ)
  obtain ⟨g,hg,spec⟩ := postprocess hs hf
  refine ⟨g,hg,fun i => ?_⟩
  obtain ⟨n,hn,h⟩ := e i
  exact ⟨_,spec i.ix n hn,correct i _ h⟩

end RestrictionTask

theorem proposition316 (T : Tree (P.alphabet c) D φ) (Ψ : Functional) :
    ∃ (b : Schedule) (U : Tree (P.alphabet b) D φ), P.Refines T U ∧
      ((∀ X, U.Branch X → ∀ Y, ¬ Ψ.Computes X Y) ∨
        ∃ (s : Schedule) (V : Tree (P.alphabet s) (P.alphabet b) (Map.ident L)) (k : L),
          (U.comp V).Splitting Ψ k ∧ ∀ G, (P.alphabet s).Path G →
            ∃ Y, Ψ.Computes ((U.comp V).image G) Y ∧ oracle Y ≡ᵀ oracle (P.unionTable.proj k G)) := by
  let _ := labelCoding L
  let _ : Inhabited L := ⟨⊥⟩
  obtain ⟨i,rfl,rfl⟩ := RestrictionTask.descriptions T Ψ
  obtain ⟨_,_,ok⟩ := RestrictionTask.uniform316 (P := P) (c := c) (D := D) (φ := φ)
  obtain ⟨o,_,U,hU,_,_,bad,good⟩ := ok i
  refine ⟨_,U,hU,?_⟩
  cases flag : o.1.1.1 with
  | false =>
    left
    intro X hx Y h
    obtain ⟨n,hn⟩ := h o.1.1.2.2
    rw [bad flag X hx n] at hn
    contradiction
  | true =>
    obtain ⟨s,V,_,_,_,split,g⟩ := good flag
    exact .inr ⟨s,V,_,split,g⟩

end LIS
