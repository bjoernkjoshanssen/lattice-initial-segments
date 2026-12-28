module
public import LatticeInitialSegments.ReplaySound

/-! Convergence of an adaptive local computation. Take the limit of one
reply, then continue from that particular witness. The induction never
needs uniform stabilization over the infinitely many possible replies. -/
@[expose] public section
namespace LIS.Full.Dialogue
open Encodable
variable {L A : Type} [Lattice L] [BoundedOrder L] [Finite L] [Nontrivial L]
  [Primcodable L] {d : ℕ} (P : Code.Presentation L d)

/-- Both the transcript and its next command eventually stabilize.
There is no need to recognize the last change. -/
def Settles (o : Word) (k : L) (R : Evidence → A → Prop)
    (codes : Codes) (src : Query.Source) (log : ℕ → List Rows) (f : Play L A) (n : ℕ) :=
  ∃ hist : List ℕ, hist.length ≤ n ∧
    (∃ T, ∀ t ≥ T, ∀ fuel ≥ n, replay f (answer codes (src,log t,t)) fuel = hist) ∧
    Status P o k R (evidence src log) True (f hist)

variable {P} {o : Word} {k : L} {R : Evidence → A → Prop} {codes : Codes}
  {src : Query.Source} {log : ℕ → List Rows} {f : Play L A} {n : ℕ} {C : Evidence → Prop}

theorem Settles.stop (h : ∀ t, answer codes (src,log t,t) (f []) = none)
    (status : Status P o k R (evidence src log) True (f [])) :
    Settles P o k R codes src log f n :=
  ⟨[],Nat.zero_le _,⟨0,fun t _ fuel _ => replay_none (h t) fuel⟩,status⟩

theorem Settles.more {T i : ℕ} (hit : ∀ t ≥ T, answer codes (src,log t,t) (f []) = some i)
    (rest : Settles P o k R codes src log (fun hist => f (i :: hist)) n) :
    Settles P o k R codes src log f (n+1) := by
  obtain ⟨hist,len,⟨u,g⟩,status⟩ := rest
  refine ⟨i :: hist,Nat.succ_le_succ len,⟨max T u,?_⟩,status⟩
  intro t le fuel b
  obtain ⟨hT,hu⟩ := max_le_iff.mp le
  cases fuel with
  | zero => omega
  | succ m => rw [replay_cons (hit t hT),g t hu m (Nat.le_of_succ_le_succ b)]

theorem Drives.settles (d : Drives P o k R f n C) (ok : CorrectCodes P codes)
    (inc : ∀ ⦃s t⦄, s ≤ t → log s <+: log t) (known : C (evidence src log)) :
    Settles P o k R codes src log f n := by
  induction d with
  | done a out valid =>
    apply Settles.stop (by intro t; rw [out]; rfl)
    rw [out]
    exact .done a (valid _ known)
  | impossible no => exact (no _ known).elim
  | wait out no =>
    apply Settles.stop (by intro t; rw [out]; rfl)
    rw [out]
    exact .wait (no _ known)
  | split s l out pre hs lt room _ ih =>
    rcases ok.split.reply_stable inc (src,s,l) with
      ⟨no,miss⟩ | ⟨T,u,⟨z,⟨v,a,x⟩,w,b,y⟩,pu,⟨hv,hw,eq,ne,va,wb⟩,hit⟩
    · apply Settles.stop (by intro t; rw [out]; exact miss t)
      rw [out]
      exact .split s l pre hs lt room fun _ =>
        not_not.mp fun g => no ((Query.splitting_iff inc (src,s,l)).mpr g)
    · refine Settles.more (T := T) ?_
        (ih v w z a b x y hv hw eq ne ⟨known,va.seen pu,wb.seen pu⟩)
      intro t ht
      rw [out]
      exact hit t ht
  | converge s h z out pre hs le room _ ih =>
    rcases ok.converge.reply_stable inc (src,(s,h),z) with
      ⟨no,miss⟩ | ⟨T,u,⟨w,a,x⟩,pu,⟨hw,wa⟩,hit⟩
    · apply Settles.stop (by intro t; rw [out]; exact miss t)
      rw [out]
      exact .converge s h z pre hs le room fun _ v hv b g =>
        no ((Query.convergence_iff (src,(s,h),z)).mpr ⟨v,b,hv,g⟩)
    · refine Settles.more (T := T) ?_ (ih w a x hw ⟨known,wa.seen pu⟩)
      intro t ht
      rw [out]
      exact hit t ht

/-- Evidence and goal for a single extension request. -/
def Result (P : Code.Presentation L d) (r : Request L) (E : Evidence) (final : Prop) :=
  Status P (read r.1 r.2.1) r.2.2.2
    (Batch P r.1 r.2.1 (height r) r.2.2.2) E final

variable (P)

/-- Uniform in the request, functional index, base, parent snapshot and
clock. The log can be bounded or noncomputable. Only its current value
is supplied as input. No no-conflict promise is assumed. -/
theorem local_approximation :
    ∃ run : Request L × Feed → Command L (List Rows), Computable run ∧
      ∀ r, Good P r.1 → (product P).Legal r.2.1 → r.2.1.length < r.1.length →
        ∀ (src : Query.Source) (log : ℕ → List Rows),
          (∀ ⦃s t⦄, s ≤ t → log s <+: log t) →
          (∀ t, Result P r (evidence src (fun _ => log t)) False (run (r,src,log t,t))) ∧
          (∀ t, Result P r (evidence src log) False (run (r,src,log t,t))) ∧
          ∃ cmd T, (∀ t ≥ T, run (r,src,log t,t) = cmd) ∧
            Result P r (evidence src log) True cmd := by
  obtain ⟨f,hf,correct⟩ := extension_controller P
  obtain ⟨i,si,_⟩ := Query.splitting_monitor P
  obtain ⟨j,cj,_⟩ := Query.convergence_monitor P
  have ok : CorrectCodes P (i,j) := ⟨si,cj⟩
  refine ⟨runStage f (i,j),runStage_comp hf _,?_⟩
  intro r good legal b src log inc
  obtain ⟨n,_,h⟩ := correct r good legal b
  refine ⟨fun t => h.safe ok (src := src) (log := fun _ => log t) trivial
    (s := t) (List.prefix_refl _) t t,fun t =>
      h.safe ok (src := src) (log := log) trivial (s := t) (List.prefix_refl _) t t,?_⟩
  obtain ⟨hist,_,⟨T,g⟩,status⟩ := h.settles ok inc (src := src) trivial
  refine ⟨f r hist,max T n,?_,status⟩
  intro t le
  obtain ⟨a,b⟩ := max_le_iff.mp le
  exact congrArg (f r) (g t a t b)

end LIS.Full.Dialogue
