module
public import LatticeInitialSegments.PairList

/-! Replay a finite sequence of prescribed pairs. Each completed pair owns
seven consecutive replies. On a wait or an unanswered question the fold
propagates that exact command through all remaining jobs. -/
@[expose] public section
namespace LIS.Full.Dialogue

variable {L : Type}

def update (rows : Rows) (j : ℕ) (b : Patch) : Rows :=
  rows.map fun v => (v.1,v.2 ++ applyPatch b (v.1.getD j 0))

def job (k : L) (rows : Rows) (u : Task) : Job L :=
  (k,(lookup u.1.1 rows,lookup u.1.2 rows),u.2,u.1.1.getD u.2 0,u.1.2.getD u.2 0)

abbrev Runner (L : Type) := Job L → Play L Patch
abbrev Buffer (L : Type) := Command L Rows × List ℕ

def current (c : Command L Rows) : Rows := ((c.getD (none,[],none,0,0)).1).getD []

def advance (f : Runner L) (k : L) (b : Buffer L) (u : Task) : Buffer L :=
  let c := f (job k (current b.1) u) (b.2.take 7)
  (relay b.1 (fun rows => relay c (fun a => done (update rows u.2 a))),b.2.drop 7)

def loop (f : Runner L) (k : L) (us : List Task) (r : Rows) : Play L Rows :=
  fun hist => (us.foldl (advance f k) (done r,hist)).1

theorem stuck (f : Runner L) (k : L) (us : List Task) (c : Command L Rows)
    (stop : ∀ g : Rows → Command L Rows, relay c g = c) (hist : List ℕ) :
    (us.foldl (advance f k) (c,hist)).1 = c := by
  induction us generalizing hist with
  | nil => rfl
  | cons u us ih =>
    rw [List.foldl_cons]
    simp only [advance,stop]
    exact ih _

theorem loop_cons (f : Runner L) (k : L) (u : Task) (us : List Task) (r : Rows) :
    loop f k (u :: us) r = chain 7 (f (job k r u)) (fun a => loop f k us (update r u.2 a)) := by
  funext hist
  change (us.foldl (advance f k)
    (relay (f (job k r u) (hist.take 7)) (fun a => done (update r u.2 a)), hist.drop 7)).1 =
    relay (f (job k r u) (hist.take 7)) (fun a => loop f k us (update r u.2 a) (hist.drop 7))
  cases f (job k r u) (hist.take 7) with
  | none => exact stuck f k us none (fun _ => rfl) _
  | some c =>
    rcases c with ⟨_|a,q⟩
    · exact stuck f k us (some (none,q)) (fun _ => rfl) _
    · rfl

theorem update_pr : Primrec (fun t : Rows × ℕ × Patch => update t.1 t.2.1 t.2.2) := by
  let T := (Rows × ℕ × Patch) × Word × Word
  have x : Primrec (fun t : T => t.2.1) := .comp .fst .snd
  have letter := (Primrec.list_getD 0).comp x (Primrec.fst.comp (Primrec.snd.comp .fst))
  have image := patch_pr.comp (Primrec.snd.comp (Primrec.snd.comp .fst)) letter
  exact Primrec.list_map
    (g := fun (t : Rows × ℕ × Patch) (v : Word × Word) =>
      (v.1,v.2 ++ applyPatch t.2.2 (v.1.getD t.2.1 0)))
    .fst (x.pair (Primrec.list_append.comp (.comp .snd .snd) image))

variable [Primcodable L]

theorem current_pr : Primrec (current (L := L)) :=
  Primrec.option_getD.comp (Primrec.fst.comp
    (Primrec.option_getD.comp .id (.const _))) (.const [])

theorem job_pr : Primrec (fun t : L × Rows × Task => job t.1 t.2.1 t.2.2) := by
  let T := L × Rows × Task
  have p : Primrec (fun t : T => t.2.2.1) := .comp .fst (.comp .snd .snd)
  have j : Primrec (fun t : T => t.2.2.2) := .comp .snd (.comp .snd .snd)
  have r : Primrec (fun t : T => t.2.1) := .comp .fst .snd
  have a := Primrec.fst.comp p
  have b := Primrec.snd.comp p
  exact Primrec.fst.pair (((lookup_pr.comp a r).pair (lookup_pr.comp b r)).pair
    (j.pair (((Primrec.list_getD 0).comp a j).pair ((Primrec.list_getD 0).comp b j))))

def combine (x : Command L Rows × ℕ × Command L Patch) : Command L Rows :=
  relay x.1 fun r => relay x.2.2 fun a => done (update r x.2.1 a)

theorem combine_pr : Primrec (combine (L := L)) := by
  unfold combine
  apply relay_pr Primrec.fst
  change Primrec (fun t : (Command L Rows × ℕ × Command L Patch) × Rows =>
    relay t.1.2.2 (fun a => done (update t.2 t.1.2.1 a)))
  apply relay_pr (Primrec.snd.comp (Primrec.snd.comp Primrec.fst))
  exact done_pr.comp (update_pr.comp ((Primrec.snd.comp .fst).pair
    ((Primrec.fst.comp (Primrec.snd.comp (Primrec.fst.comp .fst))).pair .snd)))

theorem advance_comp {f : Runner L} (c : Computable₂ f) :
    Computable (fun t : L × Buffer L × Task => advance f t.1 t.2.1 t.2.2) := by
  let T := L × Buffer L × Task
  have a : Computable (fun t : T => t.2.1.1) := .comp .fst (.comp .fst .snd)
  have h : Computable (fun t : T => t.2.1.2) := .comp .snd (.comp .fst .snd)
  have u : Computable (fun t : T => t.2.2) := .comp .snd .snd
  have j := job_pr.to_comp.comp (Computable.fst.pair ((current_pr.to_comp.comp a).pair u))
  have call := c.comp j (Primrec.list_take.to_comp.comp (.const 7) h)
  have out := combine_pr.to_comp.comp (a.pair ((Computable.snd.comp u).pair call))
  exact out.pair (Primrec.list_drop.to_comp.comp (.const 7) h)

theorem loop_comp {f : Runner L} (c : Computable₂ f) :
    Computable (fun t : (L × List Task × Rows) × List ℕ => loop f t.1.1 t.1.2.1 t.1.2.2 t.2) := by
  let T := (L × List Task × Rows) × List ℕ
  have a : Computable (fun t : T => (done (L := L) t.1.2.2,t.2)) :=
    (done_pr.to_comp.comp (.comp .snd (.comp .snd .fst))).pair .snd
  have jobs : Computable (fun t : T => t.1.2.1) := .comp .fst (.comp .snd .fst)
  have k : Computable (fun t : T => t.1.1) := .comp .fst .fst
  have step := (advance_comp c).comp ((k.comp Computable.fst).pair Computable.snd)
  have go := fold_comp (b := fun t : T => fun z : Buffer L × Task =>
    advance f t.1.1 z.1 z.2) jobs a step
  exact Computable.fst.comp go

end LIS.Full.Dialogue
