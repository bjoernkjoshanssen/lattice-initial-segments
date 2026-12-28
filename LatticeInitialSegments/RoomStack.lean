module
public import LatticeInitialSegments.RoomImage

/-! Termination of one recursive request on a sound history. The
induction is on the actual finite chain, with no bound on real time.
It accounts for corrections during descent and all publications on
the way back. -/
@[expose] public section
namespace LIS.Full.Splitting.Cover
open Guess Dialogue Machine Encodable
set_option synthInstance.maxSize 4096

variable {p : Policy} {hp : Computable₂ p} {M : Engine} {j t u v n : ℕ}
  {ps : Pending} {b : Reply} {w : Work} {f g : Chain} {o : Node} {x : Word}

/-- The saved ticket identifies the exact frame which interrupted
the request. Its preferred word has already obtained older coverage. -/
inductive Stopped (hp : Computable₂ p) (u : ℕ) : Chain → Chain → ℕ → Prop where
  | here {o : Node} {k : Stage o} {i : ℕ} {r : Route} {src : Query.Source}
      {x s : Word} {f : Chain} {t n h z : ℕ} {a : Option ℕ} {b : Reply} {w : Work}
      (before : t ≤ u) (start : Local hp t i r src k x)
      (pre : read ((publication hp).rows i t) x <+: s) (legal : (Switch.space o).Legal s)
      (cause : Cause hp r src k s a h z)
      (ready : Ready hp u f o (src.2 ++ s)) :
      Stopped hp u (writer o i r src (num k) :: f) f
        (refuse (save (address f i b w) r src ((publication hp).rows i t,x,n,k)) s a h z)
  | skip {a : Frame} {f g : Chain} {c : ℕ} (older : Stopped hp u f g c) :
      Stopped hp u (a :: f) g c

theorem Stopped.fewer {c : ℕ} (h : Stopped hp u f g c) :
    (active g).length < (active f).length := by
  induction h with
  | here => rw [active_writer,List.length_cons]; exact Nat.lt_succ_self _
  | @skip a f g c _ ih =>
    unfold active at *
    rw [List.filterMap_cons]
    split <;> first | exact ih | exact Nat.lt_succ_of_lt ih

theorem Stopped.later {c : ℕ} (h : Stopped hp u f g c) (le : u ≤ v) :
    Stopped hp v f g c := by
  induction h with
  | here before start pre legal cause ready =>
    exact .here (before.trans le) start pre legal cause (ready.later le)
  | skip _ ih => exact .skip ih

def notice (c : ℕ) : Refusal := unpack c
def rest (c : ℕ) := (resume (notice c).1).1
def target (c : ℕ) := (notice c).1.2.2.2.1.2 ++ (notice c).2.1

theorem notice_refuse (d : Ticket) (s : Word) (a : Option ℕ) (h z : ℕ) :
    notice (refuse d s a h z) = (d,s,a,h,z) := unpack_encode _

theorem Stopped.position {c : ℕ} (h : Stopped hp t f g c) :
    rest c = g ∧ Ready hp t g (notice c).1.1 (target c) := by
  induction h with
  | here _ _ _ _ _ ready =>
    rw [rest,target,notice_refuse,resume_save]
    exact ⟨rfl,ready⟩
  | skip _ ih => exact ih

def Aborted (hp : Computable₂ p) (j t : ℕ) (f : Chain) (x : Word) (caller : ℕ) :=
  ∃ g c, Stopped hp t f g c ∧ image p t f x <+: image p t g (target c) ∧
    At hp t [] (active g) (returning j (caller,some c) [])

theorem Aborted.skip {c : ℕ} {y : Word} (a : Aborted hp j t f y c) (q : Frame)
    (e : image p t (q :: f) x = image p t f y) :
    Aborted hp j t (q :: f) x c := by
  obtain ⟨g,id,stop,pre,last⟩ := a
  exact ⟨g,id,.skip stop,e.symm ▸ pre,last⟩

/-- Stop just before publishing the caller's pending work. An older
exit bypasses the entire list, even if this call was itself made to
secure an interruption. -/
theorem Ready.run (h : Ready hp v f o x) (H : Handler M j p) (le : v ≤ t)
    (first : At hp t ps (active f) (down j (f,x,n,b,w))) :
    ∃ u, t < u ∧ out p u = out p t ∧
      ((Grant hp u f o x n ∧ At hp u ps (active f) (returning j b w)) ∨
        Aborted hp j u f x b.1) := by
  induction h generalizing t ps n b w with
  | root legal =>
    obtain ⟨same,next⟩ := first.descend H
    exact ⟨t+1,Nat.lt_succ_self _,same,.inl ⟨fun _ h _ _ => .root h,next⟩⟩
  | @switch z a x f base legal _ ih =>
    obtain ⟨same,next⟩ := first.descend H
    change At hp (t+1) ps (active f)
      (down j (f,Switch.image (z,a) x,Switch.demand (z,a) n,b,w)) at next
    obtain ⟨u,lt,eq,ok|bad⟩ := ih (Nat.le_succ_of_le le) next
    · exact ⟨u,Nat.lt_of_succ_lt lt,eq.trans same,.inl ⟨ok.1.switch base legal,ok.2⟩⟩
    · exact ⟨u,Nat.lt_of_succ_lt lt,eq.trans same,.inr (bad.skip _ rfl)⟩
  | @cone o a x f base _ _ ih =>
    obtain ⟨same,next⟩ := first.descend H
    change At hp (t+1) ps (active f) (down j (f,a ++ x,a.length + n,b,w)) at next
    obtain ⟨u,lt,eq,ok|bad⟩ := ih (Nat.le_succ_of_le le) next
    · exact ⟨u,Nat.lt_of_succ_lt lt,eq.trans same,.inl ⟨ok.1.cone base,ok.2⟩⟩
    · exact ⟨u,Nat.lt_of_succ_lt lt,eq.trans same,.inr (bad.skip _ rfl)⟩
  | @grow o k i r src x f here _ ih =>
    obtain ⟨same,next⟩ := first.descend H
    have later := Nat.le_succ_of_le le
    have h := here.later later
    change At hp (t+1) ps (i :: active f) (beginCall j
      (save (address f i b w) r src ((publication hp).rows i (t+1),x,n,k))) at next
    obtain ⟨s,ts,eq,proposal⟩ := h.propose H next
    have old := read_prefix ((publication hp).rows_prefix i later) x here.len
    have vs := later.trans ts.le
    have start := eq.trans same
    rcases proposal with ⟨rows,ok,go⟩|⟨stem,a,delay,z,pre,legal,cause,go⟩
    · rw [← old] at go
      obtain ⟨u,su,same',grant|bad⟩ := ih vs go
      · obtain ⟨cover,last⟩ := grant
        rw [old] at cover
        have valid : Good (table (owner p u i)) rows := by
          rw [(h.later (ts.le.trans su.le)).node]
          exact ok.good
        obtain ⟨final,written,up⟩ := last.publish ok.earlier valid H
        have room := h.grant ok (ts.le.trans (Nat.le_succ_of_le su.le)) written
          (cover.later (Nat.le_succ u))
        exact ⟨u+1,by omega,final.trans (same'.trans start),.inl ⟨room,up⟩⟩
      · exact ⟨u,by omega,same'.trans start,.inr (bad.skip _ (by
          rw [image_writer hp,← read_prefix ((publication hp).rows_prefix i (le_trans vs su.le)) _ here.len]))⟩
    · rw [← old] at go
      obtain ⟨u,su,same',grant|bad⟩ := ih vs go
      · obtain ⟨cover,last⟩ := grant
        rw [old] at cover
        have ready := cover.prepend h.base legal pre le_rfl
        refine ⟨u,by omega,same'.trans start,.inr
          ⟨f,_,.here (ts.le.trans su.le) h pre legal cause ready,?_,last⟩⟩
        rw [image_writer hp,← read_prefix ((publication hp).rows_prefix i (ts.le.trans su.le)) _ h.len,
          target,notice_refuse]
        exact (ready.order ((List.prefix_append_right_inj _).mpr pre)).1
      · exact ⟨u,by omega,same'.trans start,.inr (bad.skip _ (by
          rw [image_writer hp,← read_prefix ((publication hp).rows_prefix i (le_trans vs su.le)) _ here.len]))⟩

end LIS.Full.Splitting.Cover
