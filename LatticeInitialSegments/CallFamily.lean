module
public import LatticeInitialSegments.ExtensionCall

/-! Dispatch all extensions for a fixed presentation. An address contains
a family number and a complete request. The caller's own return data
is an arbitrary natural number. Distinct families can share one policy. -/
@[expose] public section
namespace LIS.Full.Machine
open Encodable Dialogue
set_option synthInstance.maxSize 2048

abbrev CallData (L : Type) := ℕ × Route × Query.Source × Request L
abbrev Controller (L : Type) := Request L → Play L (List Rows)

variable {L : Type} [Primcodable L]

def address (family : ℕ) (d : CallData L) := encode (family,encode d)

def invoke (family : ℕ) (codes : Codes) (f : Controller L) (d : CallData L) :=
  call (address family d) d.2.1 codes d.2.2.1 (f d.2.2.2)

theorem address_pr (family : ℕ) : Primrec (address (L := L) family) :=
  Primrec.encode.comp ((Primrec.const family).pair Primrec.encode)

variable {f : Controller L} {other : Policy} {family : ℕ} {codes : Codes}

theorem invoke_comp (hf : Computable₂ f) : Computable₂ (invoke family codes f) := by
  let T := CallData L × List ℕ
  have d : Computable (fun z : T => z.1.2) := .comp .snd .fst
  have src := Computable.fst.comp (Computable.snd.comp d)
  have cmd := hf.comp (Computable.snd.comp (.comp .snd d)) Computable.snd
  have cfg := (Computable.fst.comp d).pair ((Computable.const codes).pair src)
  have q := ask_pr.to_comp.comp (cfg.pair cmd)
  have n := ((address_pr family).to_comp.comp (Computable.fst (α := CallData L)
    (β := List ℕ))).pair (Computable.snd.pair (.const ([] : Word)))
  exact (Computable.const ((0,[]) : Op)).pair (q.pair n)

variable [Inhabited L]

def serve (family : ℕ) (codes : Codes) (f : Controller L) (other : Policy) : Policy :=
  fun t x =>
    let e := top x.2
    let key : ℕ × ℕ := unpack e.1.2.1
    if key.1 = family ∧ e.2.isSome = true then
      invoke family codes f (unpack key.2) (e.1.2.2.1 ++ [e.2.getD 0])
    else other t x

theorem serve_comp (hf : Computable₂ f) (co : Computable₂ other) :
    Computable₂ (serve family codes f other) := by
  let T := ℕ × Config
  have e : Primrec (fun z : T => top z.2.2) := top_pr.comp (.comp .snd .snd)
  have note := Primrec.snd.comp (Primrec.fst.comp e)
  have key := (unpack_pr (A := ℕ × ℕ)).comp (Primrec.fst.comp note)
  have a := Primrec.snd.comp e
  have test := (Primrec.eq.comp (Primrec.fst.comp key) (.const family)).and
    (Primrec.eq.comp (Primrec.option_isSome.comp a) (.const true))
  have h := Primrec.list_concat.comp (Primrec.fst.comp (Primrec.snd.comp note))
    (Primrec.option_getD.comp a (.const 0))
  have go := (invoke_comp (family := family) (codes := codes) hf).comp
    (unpack_pr.to_comp.comp (Primrec.snd.comp key).to_comp) h.to_comp
  have result := Computable.cond test.decide.to_comp go (show Computable (fun z : T =>
    other z.1 z.2) from co)
  refine result.of_eq ?_
  rintro ⟨t,x⟩
  simp [serve,Bool.cond_eq_ite]

theorem handles_serve (d : CallData L) :
    Handles (serve family codes f other) (address family d) d.2.1 codes d.2.2.1 (f d.2.2.2) := by
  intro t x i name answer
  simp only [serve,name,address,unpack_encode,answer]
  simp [invoke,address]

/-- Installing another handler at a different family number preserves
all previously verified return addresses, even from a different lattice. -/
theorem Handles.serve {M A : Type} [Primcodable M] {play : Play M A}
    {r : Route} {src : Query.Source} {old : Codes} {tag : ℕ}
    (ok : Handles other tag r old src play)
    (distinct : (unpack tag : ℕ × ℕ).1 ≠ family) :
    Handles (Machine.serve family codes f other) tag r old src play := by
  intro t x i name answer
  simp only [Machine.serve,name,distinct,false_and,↓reduceIte]
  exact ok t x i name answer

end LIS.Full.Machine
