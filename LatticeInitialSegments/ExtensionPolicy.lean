module
public import LatticeInitialSegments.CallFamily

/-! The final instruction occurs on the very next step. Its command and
the caller's return data are recoverable from the new top entry. -/
@[expose] public section
namespace LIS.Full.Machine
open Dialogue
set_option synthInstance.maxSize 2048

theorem final_step {p : Policy} (c : Computable₂ p) {u : ℕ} {i : Instruction}
    (ins : p u (run p u) = i)
    (kept : (Machine.watch (publication c)).Permanent (history p)
      (history p u ++ [(entry (run p u) (p u (run p u)),none)])) :
    let e : Event := (entry (run p u) i,none)
    history p (u+1) = history p u ++ [e] ∧
      (Machine.watch (publication c)).Sound (history p (u+1)) ∧
      (run p (u+1)).1 = execute (run p u).1 i.1 e := by
  intro e
  rw [ins] at kept
  have clean : (Machine.watch (publication c)).Sound (history p u ++ [e]) := kept.1
  have same : view (run p u).1.1 u = reader (publication c) u :=
    funext fun r => (parent_rows c u r).symm
  have clear (a : Event) (mem : a ∈ history p u) : bad (view (run p u).1.1 u) u a = false := by
    rw [same]
    exact clean a (List.mem_append_left _ mem) u
  have no : (supply (reader (publication c) u) u i.2.1).isSome = false :=
    clean e (List.mem_append_right _ List.mem_cons_self) u
  have neg : issue (view (run p u).1.1 u) u (entry (run p u) i) = e := by
    rw [same]
    exact Prod.ext rfl (Option.isNone_iff_eq_none.mp (Option.isSome_eq_false_iff.mp no))
  obtain ⟨r,h⟩ := advance u i ins clear
  rw [neg] at r h
  exact ⟨h,h.symm ▸ clean,r⟩

variable {L : Type} [Lattice L] [BoundedOrder L] [Finite L] [Nontrivial L]
  [Primcodable L] [Inhabited L] {d : ℕ} (P : Code.Presentation L d)

/-- One computable policy services all saved requests for this presentation.
The surrounding policy handles ordinary instructions and negative answers.
From the start of a request on a sound history to its permanent exit, the
history grows by one entry per positive answer and one for the exit. -/
theorem extension_policy :
    ∃ (codes : Codes) (f : Controller L), CorrectCodes P codes ∧ Computable₂ f ∧
      ∀ (family : ℕ) (other : Policy), Computable₂ other →
      let p := serve family codes f other
      ∃ c : Computable₂ p,
      ∀ (caller : ℕ) (r : Route) (src : Query.Source) (a : Request L),
        Good P a.1 → (product P).Legal a.2.1 → a.2.1.length < a.1.length →
      let startCall := invoke family codes f (caller,r,src,a)
      ∀ t, (Machine.watch (publication c)).Sound (history p t) →
        p t (run p t) = startCall [] →
        ∃ s > t, ∃ h : List ℕ, h.length ≤ 7 * ((product P).level (height a)).length ^ 2 ∧
          (history p s).length = (history p t).length + h.length + 1 ∧
          (Machine.watch (publication c)).Sound (history p s) ∧
          top (history p s) = (entry (run p t) (startCall h),none) ∧
          (run p s).1.2 = (bif (startCall h).2.1.isSome then (freeze (run p t).1).2
            else (run p t).1.2) ∧
          (∀ w ∈ ((publication c).state t).now.pending,
            (publication c).rows w.key s = (publication c).rows w.key t) ∧
          Result P a (evidence src ((publication c).parent r).rows) True (f a h) := by
  obtain ⟨codes,f,ok,hf,runCall⟩ := extension_call P
  refine ⟨codes,f,ok,hf,?_⟩
  intro family other co p
  have c : Computable₂ p := serve_comp hf co
  refine ⟨c,?_⟩
  intro caller r src a good legal len startCall t clean first
  let data : CallData L := (caller,r,src,a)
  obtain ⟨u,le,h,b,n,same,stay,bases,atEnd,perm,result⟩ :=
    runCall a good legal len r src (address family data) p c (handles_serve data) t clean first
  have last : p u (run p u) = startCall h := atEnd
  obtain ⟨hist,sound,reg⟩ := final_step c last perm
  have entryEq : entry (run p u) (startCall h) = entry (run p t) (startCall h) := by
    unfold entry
    change stem (top (run p u).2) = stem (top (run p t).2) at stay
    rw [same,stay]
  have regs : (run p (u+1)).1 =
      (bif (startCall h).2.1.isSome then freeze (run p u).1 else (run p u).1) := by
    rw [reg]
    unfold execute pending
    change (bif ((startCall h).2.1.isSome && !false) then freeze (run p u).1
      else bif (startCall h).2.1.isSome then (run p u).1 else act (run p u).1 (0,[])) = _
    cases (startCall h).2.1.isSome <;> rfl
  refine ⟨u+1,Nat.lt_succ_of_le le,h,b,?_,sound,?_,?_,?_,result⟩
  · rw [hist,List.length_append,List.length_singleton,n]
  · rw [hist,top_snoc,entryEq]
  · rw [regs]
    cases (startCall h).2.1.isSome <;> simp [freeze,same]
  · intro w mem
    refine Eq.trans ?_ (bases w mem)
    change logs (run p (u+1)).1.1 w.key = logs (run p u).1.1 w.key
    rw [regs]
    cases (startCall h).2.1.isSome <;> rfl

end LIS.Full.Machine
