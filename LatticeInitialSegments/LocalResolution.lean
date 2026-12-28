module
public import LatticeInitialSegments.QueryMonitor

/-! A local result is either an interruption, a finite reason to wait for
revision, or a finite batch available for publication after the parent returns.
At a restarted layer, waiting actually refutes the earlier split question. -/
@[expose] public section
namespace LIS.Full

variable {log : ℕ → List Rows} {Ψ : Functional} {r : Word}

/-- Use only rows already published at t. -/
def snapshot (log : ℕ → List Rows) (Ψ : Functional) (t : ℕ) : Evidence :=
  observed (fun _ => log t) Ψ

theorem observed_supported (inc : ∀ ⦃s t⦄, s ≤ t → log s <+: log t)
    {x : Word} {z a : ℕ} (h : (observed log Ψ).holds x z a) :
    Supported (observed log Ψ) (snapshot log Ψ) (fun F => F.holds x z a) := by
  refine ⟨h,?_⟩
  obtain ⟨⟨t,u⟩,p,b,v⟩ := h
  refine ⟨t,fun s le => ⟨(0,u),p,lt_of_lt_of_le b (inc le).length_le,?_⟩⟩
  change Ψ.eval (z,read (log s) u) = some a
  rw [← read_prefix (inc le) _ b]
  exact v

variable {L : Type} [Lattice L] [BoundedOrder L] [Finite L] [Nontrivial L]
  {d : ℕ} {P : Code.Presentation L d} {k : L} {l : List Rows} {p : Word} {H : ℕ}

/-- The initial attempt is the case r = []. For a restart r is the stem
of the delayed copy. No promise, totality, or computability of the future
log is assumed. -/
theorem resolve_extension (inc : ∀ ⦃s t⦄, s ≤ t → log s <+: log t)
    (g : Good P l) (hp : (product P).Legal p) (b : p.length < l.length)
    (le : l.length ≤ H) (k : L) (r : Word) (Ψ : Functional) :
    let E := (observed log Ψ).above r
    let f := fun t => (snapshot log Ψ t).above r
    Interrupted P (read l p) k E ∨
      Supported E f (fun F => ¬ Respects P (read l p) k F) ∨
        ∃ out, Supported E f (fun F => Batch P l p H k F out) := by
  apply (extension_protocol g hp b le k).resolve
  · intro x z a h
    exact observed_supported (Ψ := Ψ) (x := r ++ x) inc h
  · exact ⟨trivial,0,fun _ _ => trivial⟩

/-- A wait inside the copy provides evidence against the earlier provisional
negative. The correction supplies a finite witness, even on a bounded log.
An even earlier revision may of course discard this checkpoint first. -/
theorem wait_refutes [Primcodable L] {c : Program}
    (ok : Query.Accepts c (Query.splitting P))
    (inc : ∀ ⦃s t⦄, s ≤ t → log s <+: log t)
    {e : ℕ} {o base : Word} (room : 2 ≤ r.length)
    (wait : ¬ Respects P o k ((observed log (FiniteUse.numbered e)).above (base ++ r))) :
    let q : Query.Splitting L := ((e,base),r,k)
    let m := Query.monitor (Q := Query.Splitting L) Query.Pair c log inc
    ∃ t i, m.bad t (q,none) = true ∧ m.fix t (q,none) = (q,some i) ∧
      (unpack i : List Rows × Query.Pair).1 <+: log t ∧
      Query.splitting P q (unpack i : List Rows × Query.Pair).1
        (unpack i : List Rows × Query.Pair).2 := by
  let q : Query.Splitting L := ((e,base),r,k)
  have yes : Query.Found (Query.splitting P) log q := by
    apply (Query.splitting_iff inc q).mpr
    intro silent
    apply wait
    intro x y hx hy _ _ eq
    change ¬ (observed log (FiniteUse.numbered e)).Clash
      (base ++ r ++ x) (base ++ r ++ y)
    rw [List.append_assoc,List.append_assoc]
    exact silent (Tail.of_legal hx room) (Tail.of_legal hy room) eq
  obtain ⟨t,bad⟩ := (ok.eventually inc q).mpr yes
  obtain ⟨i,h⟩ := ok.correction (l := log t) (t := t) (e := (q,none)) bad
  exact ⟨t,i,bad,h⟩

/-- When the older call has returned and this writer is again first, the
batch is an actual append step of the suspension machine. -/
theorem Batch.publish {E : Evidence} {out : List Rows} {w : Writer Rows}
    {n : ℕ} {logs : Log Rows} {pending : List (Writer Rows)}
    {available : List ℕ} {saved : List (Control Rows)}
    (g : Batch P w.base p H k E out)
    (run : State.Reachable ⟨n,logs,⟨w :: pending,available⟩,saved⟩) :
    ∃ next : State Rows,
      Step ⟨n,logs,⟨w :: pending,available⟩,saved⟩ next ∧ next.log w.key = out ∧
      logs w.key <+: next.log w.key ∧ (∀ j, j ≠ w.key → next.log j = logs j) := by
  obtain ⟨extra,e⟩ := g.earlier
  have same : logs w.key = w.base := run.safe.current.ready w List.mem_cons_self
  refine ⟨_,Step.publish extra,?_,?_,?_⟩
  · simp [Writer.publish,e]
  · simp [Writer.publish,same]
  · intro j hj
    simp [Writer.publish,hj]

end LIS.Full
