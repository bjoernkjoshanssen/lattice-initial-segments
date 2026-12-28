module
public import LatticeInitialSegments.CallMonitor

/-! A checkpoint need not wait for the least witness to settle. Any
correction advances the original bounded computation by one reply.
Unrefuted checkpoints have the same semantics as the stable replay. -/
@[expose] public section
namespace LIS.Full.Dialogue
variable {L A : Type} [Lattice L] [BoundedOrder L] [Finite L] [Nontrivial L]
  {d : ℕ} (P : Code.Presentation L d)

/-- The remaining computation starts at the saved transcript. The bound
counts all replies, including those preceding the checkpoint. -/
def Cursor (o : Word) (k : L) (R : Evidence → A → Prop) (E : Evidence)
    (f : Play L A) (cap : ℕ) (hist : List ℕ) :=
  ∃ n C, hist.length + n = cap ∧
    Drives P o k R (fun rest => f (hist ++ rest)) n C ∧ C E

variable {P} {o : Word} {k : L} {R : Evidence → A → Prop}
    {E : Evidence} {f : Play L A} {cap : ℕ} {hist : List ℕ}

theorem Cursor.start (d : Drives P o k R f cap (fun _ => True)) :
    Cursor P o k R E f cap [] := ⟨cap,_,Nat.zero_add _,d,trivial⟩

theorem Cursor.bound (g : Cursor P o k R E f cap hist) : hist.length ≤ cap := by
  obtain ⟨n,_,eq,_⟩ := g
  omega

theorem Cursor.current (g : Cursor P o k R E f cap hist) :
    Status P o k R E False (f hist) := by
  obtain ⟨n,C,_,d,h⟩ := g
  simpa only [List.append_nil] using d.current h

variable [Primcodable L] {codes : Codes} {src : Query.Source} {log : ℕ → List Rows}

/-- Apply either an immediate positive answer or one discovered later,
using exactly the rows from the stage that supplied it. -/
theorem Cursor.advance (g : Cursor P o k R (evidence src log) f cap hist)
    (ok : CorrectCodes P codes) {t i : ℕ}
    (hit : answer codes (src,log t,t) (f hist) = some i) :
    Cursor P o k R (evidence src log) f cap (hist ++ [i]) := by
  obtain ⟨n,C,len,d,h⟩ := g
  obtain ⟨m,D,b,next,known⟩ := d.advance ok h (s := t) (t := t) (i := i)
    (List.prefix_refl (log t)) (by simpa only [List.append_nil] using hit)
  refine ⟨m,D,by simp only [List.length_append,List.length_singleton]; omega,?_,known⟩
  simpa only [List.append_assoc,List.singleton_append] using next

/-- After the scan selects this checkpoint the corrective event is
permanent as long as its predecessors are retained. Its exact code is a
valid next reply even if a smaller one becomes available later. -/
theorem Cursor.resume (g : Cursor P o k R (evidence src log) f cap hist)
    (ok : CorrectCodes P codes)
    (inc : ∀ ⦃s t⦄, s ≤ t → log s <+: log t) {t : ℕ}
    (bad : (watch codes log inc).bad t (save src f hist) = true) :
    ∃ i, (watch codes log inc).fix t (save src f hist) = ((src,hist,f hist),some i) ∧
      Cursor P o k R (evidence src log) f cap (hist ++ [i]) ∧
      hist.length < cap := by
  have hit : (answer codes (src,log t,t) (f hist)).isSome = true := bad
  obtain ⟨i,hi⟩ := Option.isSome_iff_exists.mp hit
  have next := g.advance ok hi
  exact ⟨i,Prod.ext rfl hi,next,by have := next.bound; simp at this; omega⟩

/-- If a saved question is never refuted, its own negative outcome is
valid on the union of the log, even when publication stops. -/
theorem Cursor.survive (g : Cursor P o k R (evidence src log) f cap hist)
    (ok : CorrectCodes P codes)
    (inc : ∀ ⦃s t⦄, s ≤ t → log s <+: log t)
    (clean : ∀ t, (watch codes log inc).bad t (save src f hist) = false) :
    Status P o k R (evidence src log) True (f hist) := by
  obtain ⟨n,C,_,d,h⟩ := g
  obtain ⟨v,_,⟨T,stable⟩,status⟩ := d.settles ok inc h
  have miss : answer codes (src,log T,T) (f (hist ++ [])) = none := by
    rw [List.append_nil]
    have a : (answer codes (src,log T,T) (f hist)).isSome = false := clean T
    simpa using a
  have eq : v = [] :=
    (stable T le_rfl n le_rfl).symm.trans (replay_none (f := fun r => f (hist ++ r)) miss n)
  simpa only [eq,List.append_nil] using status

/-- Once the preceding events are sound, the *actual* next event in an
oldest-first run either keeps the justified command or carries a witness
that advances the saved computation. No assumption on later events or
on the way they contribute to the log is needed. -/
theorem Cursor.permanent (g : Cursor P o k R (evidence src log) f cap hist)
    (ok : CorrectCodes P codes)
    (inc : ∀ ⦃s t⦄, s ≤ t → log s <+: log t)
    {events : ℕ → List (Ticket L A)} (run : (watch codes log inc).Run events)
    {p : List (Ticket L A)} (sound : (watch codes log inc).Sound p)
    {t : ℕ} (recorded : p ++ [save src f hist] <+: events t) :
    ((watch codes log inc).Permanent events (p ++ [save src f hist]) ∧
      Status P o k R (evidence src log) True (f hist)) ∨
    ∃ i, (watch codes log inc).Permanent events (p ++ [((src,hist,f hist),some i)]) ∧
      Cursor P o k R (evidence src log) f cap (hist ++ [i]) ∧ hist.length < cap := by
  rcases run.settle_next sound recorded with ⟨clean,kept⟩ | ⟨u,_,bad,kept⟩
  · exact .inl ⟨kept,g.survive ok inc clean⟩
  · obtain ⟨i,eq,next,b⟩ := g.resume ok inc bad
    rw [eq] at kept
    exact .inr ⟨i,kept,next,b⟩

end LIS.Full.Dialogue
