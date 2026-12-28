module
public import LatticeInitialSegments.CallReturn

/-! The whole-level extension on the revisable machine. For one finite
presentation there is a single program for all requests. A return address
selects the saved request, source and route. The bound is independent of
the work performed during interruptions. -/
@[expose] public section
namespace LIS.Full.Machine
open Dialogue
set_option synthInstance.maxSize 2048

variable {L : Type} [Lattice L] [BoundedOrder L] [Finite L] [Nontrivial L]
  [Primcodable L] {d : ℕ} (P : Code.Presentation L d)

/-- The real machine can execute this controller even though its own
publications are among the observations determining positive replies.
The final status includes the wait case, which refutes the current promise. -/
theorem extension_call :
    ∃ (codes : Codes) (f : Request L → Play L (List Rows)),
      CorrectCodes P codes ∧ Computable₂ f ∧
      ∀ (a : Request L), Good P a.1 → (product P).Legal a.2.1 → a.2.1.length < a.1.length →
      ∀ (r : Route) (src : Query.Source) (tag : ℕ) (next : Policy) (c : Computable₂ next),
        Handles next tag r codes src (f a) →
      ∀ t, (Machine.watch (publication c)).Sound (history next t) →
        next t (run next t) = call tag r codes src (f a) [] →
        ∃ u ≥ t, ∃ h : List ℕ, h.length ≤ 7 * ((product P).level (height a)).length ^ 2 ∧
          (history next u).length = (history next t).length + h.length ∧
          (run next u).1.2 = (run next t).1.2 ∧ out next u = out next t ∧
          (∀ w ∈ ((publication c).state t).now.pending,
            (publication c).rows w.key u = (publication c).rows w.key t) ∧
          next u (run next u) = call tag r codes src (f a) h ∧
          (Machine.watch (publication c)).Permanent (history next)
            (history next u ++ [(entry (run next u) (next u (run next u)),none)]) ∧
          Result P a (evidence src ((publication c).parent r).rows) True (f a h) := by
  obtain ⟨i,si,_⟩ := Query.splitting_monitor P
  obtain ⟨j,cj,_⟩ := Query.convergence_monitor P
  have ok : CorrectCodes P (i,j) := ⟨si,cj⟩
  obtain ⟨f,hf,correct⟩ := extension_controller P
  refine ⟨(i,j),f,ok,hf,?_⟩
  intro a good legal len r src tag next c handler t clean first
  obtain ⟨cap,bound,d⟩ := correct a good legal len
  obtain ⟨u,le,h,_,b,n,same,stay,rest⟩ :=
    complete c ok handler clean first (Cursor.start d)
  refine ⟨u,le,h,b.trans bound,n,same,stay,?_,rest⟩
  intro w mem
  have now : ((publication c).state u).now = ((publication c).state t).now :=
    congrArg control same
  have ready (s : ℕ) := ((publication c).reachable s).safe.current.ready
  exact (ready u w (now.symm ▸ mem)).trans (ready t w mem).symm

end LIS.Full.Machine
