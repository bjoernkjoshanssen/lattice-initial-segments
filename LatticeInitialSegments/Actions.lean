module
public import LatticeInitialSegments.SplitCompiler

/-! Relative programs with promises on their inputs. A branch which is
not selected need not terminate. Sequencing keeps the original input. -/
@[expose] public section
namespace LIS
open Encodable
open scoped Computability

def Action {I : Type*} {A B : Type} [Primcodable A] [Primcodable B]
    (X : RealSeq) (ix : I → A) (R : I → B → Prop) :=
  ∃ s : ℕ →. ℕ, RecursiveIn {oracle X} s ∧ ∀ i, ∃ b, encode b ∈ s (encode (ix i)) ∧ R i b

namespace Action
variable {I J : Type*} {A B C : Type} [Primcodable A] [Primcodable B] [Primcodable C]
  {X Y : RealSeq} {ix : I → A} {R : I → B → Prop} {S : I → C → Prop}

theorem lift (h : Action X ix R) (le : oracle X ≤ᵀ oracle Y) : Action Y ix R := by
  obtain ⟨s,hs,g⟩ := h
  exact ⟨s,TuringReducible.trans hs le,g⟩

theorem weaken {T : I → B → Prop} (h : Action X ix R)
    (e : ∀ i b, R i b → T i b) : Action X ix T := by
  obtain ⟨s,hs,g⟩ := h
  refine ⟨s,hs,fun i => ?_⟩
  obtain ⟨b,hb,r⟩ := g i
  exact ⟨b,hb,e i b r⟩

theorem ordinary {f : I → B} (u : Uniform ix (fun i (_ : ℕ) => f i))
    (e : ∀ i, R i (f i)) : Action X ix R := by
  obtain ⟨g,hg,d⟩ := u
  have a := (hg.comp (Computable.id.pair (.const 0))).map
    (Computable.encode.comp Computable.snd).to₂
  obtain ⟨c,hc⟩ := Nat.Partrec.Code.exists_code.mp (Partrec.bind_decode₂_iff.mp a)
  refine ⟨c.eval,Partrec.recursiveIn (Nat.Partrec.Code.eval_part.comp
    (Computable.const c) Computable.id),fun i => ⟨_,?_,e i⟩⟩
  rw [hc]
  simp only [decode₂_encode,Part.coe_some,Part.bind_some,id_eq,d,Part.map_some,encode_nat,
    Part.mem_some_iff]

theorem pure {f : A → B} (h : Computable f) (e : ∀ i, R i (f (ix i))) :
    Action X ix R := ordinary (Uniform.param h) e

private theorem return_bind (s : ℕ →. ℕ) (n : ℕ) : (Part.some n >>= s) = s n := Part.bind_some n s
private theorem fail_bind (s : ℕ →. ℕ) : (Part.none >>= s) = Part.none := Part.bind_none s

theorem pre {jx : J → C} {f : C → A} (h : Action X ix R) (hf : Computable f)
    (u : J → I) (e : ∀ j, f (jx j) = ix (u j)) : Action X jx (fun j => R (u j)) := by
  obtain ⟨s,hs,d⟩ := h
  have c := (Computable.ofOption (Primrec.decode (α := C)).to_comp).map
    ((Computable.encode.comp hf).comp Computable.snd).to₂
  refine ⟨_,RecursiveIn.iff_nat.mpr ((RecursiveIn.iff_nat.mp hs).comp
    (RecursiveIn.iff_nat.mp c.recursiveIn)),fun j => ?_⟩
  obtain ⟨b,hb,t⟩ := d (u j)
  exact ⟨b,by simpa [e,return_bind] using hb,t⟩

abbrev Next (R : I → B → Prop) := {z : I × B // R z.1 z.2}

def nextIx (ix : I → A) (R : I → B → Prop) (j : Next R) := (ix j.val.1,j.val.2)

theorem seq (h : Action X ix R)
    (k : Action X (nextIx ix R) (fun j => S j.val.1)) : Action X ix S := by
  obtain ⟨s,hs,d⟩ := h
  obtain ⟨t,ht,g⟩ := k
  have a : Nat.RecursiveIn {oracle X} (oracle id) := Oracle.liftComp Computable.id
  refine ⟨_,RecursiveIn.iff_nat.mpr ((RecursiveIn.iff_nat.mp ht).comp
    (a.pair (RecursiveIn.iff_nat.mp hs))),fun i => ?_⟩
  obtain ⟨b,hb,r⟩ := d i
  obtain ⟨c,hc,l⟩ := g ⟨(i,b),r⟩
  refine ⟨c,?_,l⟩
  rw [Part.eq_some_iff.mpr hb]
  have p := (pure_seq (f := Part) (Nat.pair (encode (ix i))) (Part.some (encode b))).trans
    (Part.map_some _ _)
  rw [Part.pure_eq_some] at p
  simp only [oracle,id_eq,Part.map_eq_map,Part.map_some,p,return_bind]
  exact hc

private theorem chooseBranch {s t : ℕ →. ℕ} (hs : Nat.RecursiveIn {oracle X} s)
    (ht : Nat.RecursiveIn {oracle X} t) {p : ℕ → Bool} (hp : Computable p) :
    ∃ f : ℕ →. ℕ, Nat.RecursiveIn {oracle X} f ∧ ∀ n, f n = bif p n then s n else t n := by
  have gate (u : ℕ →. ℕ) (hu : Nat.RecursiveIn {oracle X} u)
      (b : ℕ → Bool) (hb : Computable b) :
      ∃ v : ℕ →. ℕ, Nat.RecursiveIn {oracle X} v ∧
        ∀ n, v n = bif b n then u n else Part.some 0 := by
    have arg := Oracle.liftComp (X := X) (Primrec₂.natPair.to_comp.comp Computable.id
      (Computable.cond hb (.const 1) (.const 0)))
    refine ⟨_,(Nat.RecursiveIn.zero.prec (hu.comp .left)).comp arg,fun n => ?_⟩
    cases e : b n <;> simp [oracle,e,Part.bind_eq_bind,show (0 : Part ℕ) = Part.some 0 from rfl,return_bind]
  obtain ⟨u,hu,a⟩ := gate s hs p hp
  obtain ⟨v,hv,b⟩ := gate t ht (fun n => !(p n)) (Primrec.not.to_comp.comp hp)
  have plus := Oracle.liftComp (X := X) (Primrec.nat_add.comp Code.size_pr Code.bits_pr).to_comp
  refine ⟨_,plus.comp (hu.pair hv),fun n => ?_⟩
  rw [a,b]
  cases e : p n with
  | true =>
    cases h : s n using Part.induction_on <;>
      simp [Code.size,Code.bits,seq_eq_bind_map,Part.bind_eq_bind,Part.map_eq_map,return_bind,fail_bind,oracle]
  | false =>
    cases h : t n using Part.induction_on <;>
      simp [Code.size,Code.bits,seq_eq_bind_map,Part.bind_eq_bind,Part.map_eq_map,return_bind,fail_bind,oracle]

theorem branch [Inhabited A] {p : A → Bool} (hp : Computable p)
    (yes : Action X (fun i : {i // p (ix i) = true} => ix i.val) (fun i => R i.val))
    (no : Action X (fun i : {i // p (ix i) = false} => ix i.val) (fun i => R i.val)) :
    Action X ix R := by
  obtain ⟨s,hs,g⟩ := yes
  obtain ⟨t,ht,d⟩ := no
  obtain ⟨f,hf,h⟩ := chooseBranch (RecursiveIn.iff_nat.mp hs) (RecursiveIn.iff_nat.mp ht)
    (hp.comp unpack_pr.to_comp)
  refine ⟨f,RecursiveIn.iff_nat.mpr hf,fun i => ?_⟩
  rw [h,unpack_encode]
  cases e : p (ix i) with
  | true => exact g ⟨i,e⟩
  | false => exact d ⟨i,e⟩

end Action
end LIS
