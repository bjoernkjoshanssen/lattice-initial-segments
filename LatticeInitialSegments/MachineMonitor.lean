module
public import LatticeInitialSegments.CodedQuestion

/-! A common chronological history for all frames. Each event keeps the
writer stack before an instruction, its continuation data, the preceding
positive replies and the committed physical stem. An ordinary instruction
has no question. A negative answer saves the writer stack until revision. -/
@[expose] public section
namespace LIS.Full.Machine
set_option synthInstance.maxSize 2048

abbrev Pile := List (ℕ × List Rows) × List ℕ
abbrev Note := ℕ × List ℕ × Word
abbrev Entry := (Option Question × Pile) × Note
abbrev Event := Entry × Option ℕ

def control (a : Pile) : Control Rows :=
  ⟨a.1.map (fun w => ⟨w.1,w.2⟩),a.2⟩

def pending (e : Event) := e.1.1.1.isSome && !e.2.isSome

def saved (e : Event) : Option (Control Rows) :=
  bif pending e then some (control e.1.1.2) else none

def issue (v : Reader) (t : ℕ) (k : Entry) : Event :=
  (k,supply v t k.1.1)

def bad (v : Reader) (t : ℕ) (e : Event) :=
  !e.2.isSome && (issue v t e.1).2.isSome

theorem bad_mono {u v : Reader} {s t : ℕ} {e : Event}
    (inc : ∀ r, u r <+: v r) (le : s ≤ t) (h : bad u s e = true) :
    bad v t e = true := by
  obtain ⟨no,hit⟩ := Bool.and_eq_true_iff.mp h
  exact Bool.and_eq_true_iff.mpr ⟨no,supply_mono inc le hit⟩

theorem repaired {u : Reader} {s : ℕ} {e : Event} (h : bad u s e = true)
    (v : Reader) (t : ℕ) : bad v t (issue u s e.1) = false := by
  have hit := (Bool.and_eq_true_iff.mp h).2
  simp only [bad,hit,Bool.not_true,Bool.false_and]

theorem saved_bad {u : Reader} {s : ℕ} {e : Event} (h : bad u s e = true) :
    saved e = some (control e.1.1.2) ∧ saved (issue u s e.1) = none := by
  obtain ⟨no,hit⟩ := Bool.and_eq_true_iff.mp h
  have has : e.1.1.1.isSome = true := by
    change (supply u s e.1.1.1).isSome = true at hit
    cases g : e.1.1.1 with
    | none => rw [g] at hit; contradiction
    | some _ => rfl
  simp only [saved,pending,no,has,hit,Bool.not_true,Bool.and_false,Bool.true_and]
  exact ⟨rfl,rfl⟩

def watch (p : Publication) : Monitor Event where
  bad t := bad (fun r => (p.parent r).rows t) t
  fix t e := issue (fun r => (p.parent r).rows t) t e.1
  persists le := bad_mono (fun r => (p.parent r).inc le) le
  fixed h t := repaired h _ t

/-- The finite scan also makes sense before a publication run exists. -/
def scan (v : Reader) (t : ℕ) (e : Event) (l : List Event) :=
  l.foldr (fun a rest => bif bad v t a then [issue v t a.1] else a :: rest) [e]

theorem scan_eq {m : Monitor Event} {s t : ℕ} {v : Reader}
    (test : ∀ a, m.bad s a = bad v t a) (fix : ∀ a, m.fix s a = issue v t a.1)
    (e : Event) (l : List Event) : scan v t e l = m.advance s e l := by
  induction l with
  | nil => rfl
  | cons a l ih =>
    simp only [scan,List.foldr_cons,Monitor.advance,test,fix] at ih ⊢
    rw [ih]
    cases bad v t a <;> rfl

theorem scan_cases (v : Reader) (t : ℕ) (e : Event) (l : List Event) :
    ((∀ a ∈ l, bad v t a = false) ∧ scan v t e l = l ++ [e]) ∨
    ∃ p a post, l = p ++ a :: post ∧ (∀ x ∈ p, bad v t x = false) ∧
      bad v t a = true ∧ scan v t e l = p ++ [issue v t a.1] := by
  let m : Monitor Event := {
    bad := fun _ => bad v t
    fix := fun _ a => issue v t a.1
    persists := fun _ h => h
    fixed := fun h _ => repaired h v t }
  rw [scan_eq (m := m) (s := t) (fun _ => rfl) (fun _ => rfl)]
  exact m.advance_cases t e l

theorem pending_pr : Primrec pending :=
  Primrec.and.comp (Primrec.option_isSome.comp (.comp .fst (.comp .fst .fst)))
    (Primrec.not.comp (Primrec.option_isSome.comp .snd))

theorem issue_pr : Primrec (fun z : Memory × ℕ × Entry =>
    issue (view z.1 z.2.1) z.2.1 z.2.2) := by
  have a : Primrec (fun z : Memory × ℕ × Entry => z.2.2) := .comp .snd .snd
  have k := a.pair (supply_pr.comp (Primrec.fst.pair ((Primrec.fst.comp .snd).pair
    (.comp .fst (.comp .fst a)))))
  unfold issue
  exact k

theorem bad_pr : Primrec (fun z : Memory × ℕ × Event =>
    bad (view z.1 z.2.1) z.2.1 z.2.2) := by
  have a : Primrec (fun z : Memory × ℕ × Event => z.2.2) := .comp .snd .snd
  have b := issue_pr.comp (Primrec.fst.pair ((Primrec.fst.comp .snd).pair (.comp .fst a)))
  have k := Primrec.and.comp (Primrec.not.comp (Primrec.option_isSome.comp (.comp .snd a)))
    (Primrec.option_isSome.comp (.comp .snd b))
  unfold bad
  exact k

private theorem fold_pr {M E : Type} [Primcodable M] [Primcodable E]
    {b : M × ℕ × E → Bool} {fix : M × ℕ × E → E}
    (hb : Primrec b) (hf : Primrec fix) :
    Primrec (fun z : M × ℕ × E × List E =>
      z.2.2.2.foldr (fun a rest => bif b (z.1,z.2.1,a) then [fix (z.1,z.2.1,a)]
        else a :: rest) [z.2.2.1]) := by
  let T := M × ℕ × E × List E
  let f := fun (z : T) (p : E × List E) =>
    bif b (z.1,z.2.1,p.1) then [fix (z.1,z.2.1,p.1)] else p.1 :: p.2
  have x : Primrec (fun z : T × E × List E => (z.1.1,z.1.2.1,z.2.1)) :=
    (Primrec.fst.comp .fst).pair ((Primrec.fst.comp (.comp .snd .fst)).pair (.comp .fst .snd))
  have step : Primrec₂ f := Primrec.cond (hb.comp x)
    (Primrec.list_cons.comp (hf.comp x) (.const []))
    (Primrec.list_cons.comp (.comp .fst .snd) (.comp .snd .snd))
  exact Primrec.list_foldr (h := f) (.comp .snd (.comp .snd .snd))
    (Primrec.list_cons.comp (.comp .fst (.comp .snd .snd)) (.const [])) step

theorem scan_pr : Primrec (fun z : Memory × ℕ × Event × List Event =>
    scan (view z.1 z.2.1) z.2.1 z.2.2.1 z.2.2.2) := by
  have a : Primrec (fun z : Memory × ℕ × Event => (z.1,z.2.1,z.2.2.1)) :=
    Primrec.fst.pair ((Primrec.fst.comp .snd).pair (.comp .fst (.comp .snd .snd)))
  have out := fold_pr bad_pr (issue_pr.comp a)
  unfold scan
  exact out

end LIS.Full.Machine
