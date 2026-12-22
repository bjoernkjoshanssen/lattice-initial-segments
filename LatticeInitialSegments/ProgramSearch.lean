module
public import LatticeInitialSegments.StageIteration

/-! Searching for a total program satisfying a Π₂ specification. Tests on
total programs may use the candidate as a subroutine. On arbitrary programs
we check bounded simulations, including totality as an independent obligation. -/
@[expose] public section
namespace LIS
open Encodable Nat.Partrec.Code

structure TotalProgram where
  code : Program
  run : ℕ → ℕ
  correct : Index code run

namespace TotalProgram
variable {I : Type*} {P A B C : Type} [Primcodable P] [Primcodable A]
  [Primcodable B] [Primcodable C] {ix : I → P}

abbrev Job (I : Type*) (A : Type) := I × TotalProgram × A
def desc (ix : I → P) (i : Job I A) := (ix i.1,i.2.1.code,i.2.2)

abbrev Trial (A B C : Type) := (Program × A) × (ℕ × B) × C × ℕ × ℕ

def check (c : P × Program × A → Program) (p : P) (z : Trial A B C) :=
  (evaln z.2.2.2.1 z.1.1 z.2.1.1).isSome = true ∧
  evaln z.2.2.2.2 (c (p,z.1)) (encode (z.2.1.2,z.2.2.1)) = some (encode true)

theorem check_pr {c : P × Program × A → Program} (hc : Primrec c) :
    PrimrecRel (fun p z => check (B := B) (C := C) c p z) := by
  have t : Primrec (fun z : P × Trial A B C => z.2.2.2.2) :=
    .comp .snd (.comp .snd (.comp .snd .snd))
  have u : Primrec (fun z : P × Trial A B C => z.2.2.1) := .comp .fst (.comp .snd .snd)
  have v : Primrec (fun z : P × Trial A B C => z.2.1) := .comp .fst .snd
  exact (Primrec.eq.comp (Primrec.option_isSome.comp (primrec_evaln.comp
    (((Primrec.fst.comp t).pair (.comp .fst v)).pair (.comp .fst u)))) (.const true)).and
    (Primrec.eq.comp (primrec_evaln.comp (((Primrec.snd.comp t).pair (hc.comp
      (Primrec.fst.pair v))).pair (Primrec.encode.comp ((Primrec.snd.comp u).pair
        (.comp .fst (.comp .snd (.comp .snd .snd))))))) (.const _))

theorem search [Inhabited A] [Inhabited B] [Inhabited C]
    {R : Job I A → B × C → Prop} (h : Checks (desc ix) R)
    (existsGood : ∀ i, ∃ (u : TotalProgram) (a : A), ∀ b, ∃ w, R (i,u,a) (b,w)) :
    ∃ s : ℕ →. ℕ, RecursiveIn {oracle tot} s ∧ ∀ i,
      ∃ n ∈ s (encode (ix i)), ∃ (u : TotalProgram) (a : A),
        unpack n = (u.code,a) ∧ ∀ b, ∃ w, R (i,u,a) (b,w) := by
  obtain ⟨f,hf,spec⟩ := h
  obtain ⟨c,hc,e⟩ := hf.compile
  have test : Checks ix (fun i z => check (B := B) (C := C) c (ix i) z) := by
    have u : Uniform ix (fun i (z : Trial A B C) => (ix i,z)) :=
      ⟨_,Computable.id.partrec,fun _ _ => rfl⟩
    exact (Checks.fixed (check_pr hc)).comp u
  obtain ⟨s,hs,g⟩ := test.piTwo
  refine ⟨s,hs,fun i => ?_⟩
  obtain ⟨u,a,good⟩ := existsGood i
  have valid : ∀ b : ℕ × B, ∃ w : C × ℕ × ℕ, check c (ix i) ((u.code,a),b,w) := by
    rintro ⟨n,b⟩
    obtain ⟨w,hw⟩ := good b
    have t : u.run n ∈ u.code.eval n := Part.eq_some_iff.mp (u.correct n)
    obtain ⟨k,hk⟩ := evaln_complete.mp t
    have d := e (i,u,a) (b,w)
    rw [(spec _ _).mpr hw] at d
    obtain ⟨l,hl⟩ := evaln_complete.mp (Part.eq_some_iff.mp d)
    exact ⟨(w,k,l),Option.isSome_iff_exists.mpr ⟨_,hk⟩,hl⟩
  obtain ⟨n,hn,ok⟩ := g i ⟨(u.code,a),valid⟩
  obtain ⟨p,d,eq,tests⟩ : ∃ (p : Program) (d : A), unpack n = (p,d) ∧
      ∀ b : ℕ × B, ∃ w : C × ℕ × ℕ, check c (ix i) ((p,d),b,w) :=
    ⟨_,_,Prod.eta _,ok⟩
  have total (m : ℕ) : ∃ y, p.eval m = Part.some y := by
    obtain ⟨_,h,_⟩ := tests (m,default)
    obtain ⟨y,hy⟩ := Option.isSome_iff_exists.mp h
    exact ⟨y,Part.eq_some_iff.mpr (evaln_sound hy)⟩
  choose v hv using total
  let U : TotalProgram := ⟨p,v,hv⟩
  refine ⟨n,hn,U,d,eq,fun b => ?_⟩
  obtain ⟨w,_,ans⟩ := tests (0,b)
  have r := e (i,U,d) (b,w.1)
  have a' : encode true ∈ (c (desc ix (i,U,d))).eval (encode (b,w.1)) :=
    evaln_sound (k := w.2.2) ans
  rw [r] at a'
  exact ⟨w.1,(spec _ _).mp (encode_injective (Part.mem_some_iff.mp a').symm)⟩

end TotalProgram
end LIS
