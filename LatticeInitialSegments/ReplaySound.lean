module
public import LatticeInitialSegments.Replay

/-! Safety at each stage. Even before stabilization a return and a wait
are justified by the rows in hand. A pending question can be provisional,
but already specifies a legal stem and a valid decrease or delay. -/
@[expose] public section
namespace LIS.Full.Dialogue
open Encodable

def evidence (src : Query.Source) (log : ℕ → List Rows) :=
  (observed log (FiniteUse.numbered src.1)).above src.2

variable {L A : Type} [Lattice L] [BoundedOrder L] [Finite L] [Nontrivial L]
  {d : ℕ} (P : Code.Presentation L d)

/-- At a finite stage use `final = False`. At the limit use `final = True`,
so the exact question still pending has a genuinely negative answer. -/
inductive Status (o : Word) (k : L) (R : Evidence → A → Prop) (E : Evidence)
    (final : Prop) : Command L A → Prop where
  | done (a : A) (ok : R E a) : Status o k R E final (Dialogue.done a)
  | wait (no : ¬ Respects P o k E) : Status o k R E final none
  | split (s : Word) (l : L) (pre : o <+: s) (hs : (product P).Legal s)
      (lt : l < k) (room : 2 ≤ s.length)
      (no : final → Silent P E s 2 l) :
      Status o k R E final (Dialogue.split s l)
  | converge (s : Word) (h z : ℕ) (pre : o <+: s) (hs : (product P).Legal s)
      (le : h ≤ 1) (room : h ≤ s.length)
      (no : final → ∀ w, Tail P s.length h w → ∀ a, ¬ E.holds (s ++ w) z a) :
      Status o k R E final (Dialogue.converge s h z)

structure CorrectCodes [Primcodable L] (c : Codes) : Prop where
  split : Query.Accepts c.1 (Query.splitting P)
  converge : Query.Accepts c.2 (Query.convergence P)

variable {P} {o : Word} {k : L} {R : Evidence → A → Prop}
  {f : Play L A} {n : ℕ} {C : Evidence → Prop} {E : Evidence}

/-- With the current promise intact, a stable command gives either a
result or one of the two interruptions of the local protocol. -/
theorem Status.resolve {cmd : Command L A} (a : Status P o k R E True cmd)
    (promise : Respects P o k E) :
    (∃ b, cmd = Dialogue.done b ∧ R E b) ∨ Interrupted P o k E := by
  cases a with
  | done b ok => exact .inl ⟨b,rfl,ok⟩
  | wait no => exact (no promise).elim
  | split s l pre hs lt room no => exact .inr ⟨s,pre,hs,.inl ⟨l,lt,room,no trivial⟩⟩
  | converge s h z pre hs le room no =>
    exact .inr ⟨s,pre,hs,.inr ⟨h,le,room,z,no trivial⟩⟩

variable [Primcodable L] {codes : Codes} {src : Query.Source} {log : ℕ → List Rows}

/-- The snapshot may equally well be a prefix of the rows at some stage
of a longer history. This lets the same proof certify an early batch in
the union, even if the monitor later finds another witness. -/
theorem Drives.safe (d : Drives P o k R f n C) (ok : CorrectCodes P codes)
    (known : C (evidence src log)) {l : List Rows} {s : ℕ} (p : l <+: log s) (t fuel : ℕ) :
    Status P o k R (evidence src log) False (f (replay f (answer codes (src,l,t)) fuel)) := by
  induction d generalizing fuel with
  | done a out valid =>
    rw [replay_none (by rw [out]; rfl),out]
    exact .done a (valid _ known)
  | impossible no => exact (no _ known).elim
  | wait out no =>
    rw [replay_none (by rw [out]; rfl),out]
    exact .wait (no _ known)
  | @split play _ _ r j out pre hs lt room _ ih =>
    have pending : Status P o k R (evidence src log) False (play []) := by
      rw [out]
      exact .split r j pre hs lt room False.elim
    cases fuel with
    | zero => exact pending
    | succ m =>
      cases h : answer codes (src,l,t) (play []) with
      | none => rw [replay_none h]; exact pending
      | some i =>
        rw [replay_cons h]
        rw [out] at h
        obtain ⟨u,⟨z,⟨v,a,x⟩,w,b,y⟩,pu,⟨hv,hw,eq,ne,va,wb⟩,rfl⟩ :=
          ok.split.reply_sound (x := (l,t,src,r,j)) h
        exact ih v w z a b x y hv hw eq ne
          ⟨known,va.seen (pu.trans p),wb.seen (pu.trans p)⟩ m
  | @converge play _ _ r h z out pre hs le room _ ih =>
    have pending : Status P o k R (evidence src log) False (play []) := by
      rw [out]
      exact .converge r h z pre hs le room False.elim
    cases fuel with
    | zero => exact pending
    | succ m =>
      cases hit : answer codes (src,l,t) (play []) with
      | none => rw [replay_none hit]; exact pending
      | some i =>
        rw [replay_cons hit]
        rw [out] at hit
        obtain ⟨u,⟨w,a,x⟩,pu,⟨hw,wa⟩,rfl⟩ :=
          ok.converge.reply_sound (x := (l,t,src,(r,h),z)) hit
        exact ih w a x hw ⟨known,wa.seen (pu.trans p)⟩ m

end LIS.Full.Dialogue
