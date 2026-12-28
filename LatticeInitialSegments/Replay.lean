module
public import LatticeInitialSegments.StableReply
public import LatticeInitialSegments.ExtensionProgram

/-! Run the local controller on the current snapshot. Replay from the
beginning for a bounded number of steps so that an earlier correction
automatically discards all choices made after it. -/
@[expose] public section
namespace LIS.Full.Dialogue
variable {L A : Type}

abbrev Codes := Program × Program
abbrev Feed := Query.Source × List Rows × ℕ

/-- Only a positive answer advances the transcript. -/
def answer [Primcodable L] (codes : Codes) (x : Feed) : Command L A → Option ℕ
  | some (none,s,some l,_,_) => Query.reply Query.Pair codes.1 (x.2.1,x.2.2,x.1,s,l)
  | some (none,s,none,h,z) => Query.reply Query.Answer codes.2 (x.2.1,x.2.2,x.1,(s,h),z)
  | _ => none

theorem answer_pr [Primcodable L] [Primcodable A] (codes : Codes) :
    Primrec₂ (answer (L := L) (A := A) codes) := by
  let K := Option A × Word × Option L × ℕ × ℕ
  let T := Feed × K
  have l : Primrec (fun t : T => t.1.2.1) := .comp .fst (.comp .snd .fst)
  have n : Primrec (fun t : T => t.1.2.2) := .comp .snd (.comp .snd .fst)
  have src : Primrec (fun t : T => t.1.1) := .comp .fst .fst
  have s : Primrec (fun t : T => t.2.2.1) := .comp .fst (.comp .snd .snd)
  have rest : Primrec (fun t : T => t.2.2.2.2) := .comp .snd (.comp .snd (.comp .snd .snd))
  have label : Primrec (fun t : T => t.2.2.2.1) := .comp .fst (.comp .snd (.comp .snd .snd))
  have cv := (Query.reply_pr (Q := Query.Convergence) (W := Query.Answer) codes.2).comp
    (l.pair (n.pair (src.pair ((s.pair (.comp .fst rest)).pair (.comp .snd rest)))))
  let sp := fun t : T => fun k : L =>
    Query.reply Query.Pair codes.1 (t.1.2.1,t.1.2.2,t.1.1,t.2.2.1,k)
  have sc : Primrec₂ sp :=
    (Query.reply_pr (Q := Query.Splitting L) (W := Query.Pair) codes.1).comp
      ((l.comp .fst).pair ((n.comp .fst).pair ((src.comp .fst).pair ((s.comp .fst).pair .snd))))
  have ask := Primrec.option_casesOn label cv sc
  let f := fun x (k : K) => Option.casesOn (motive := fun _ => Option ℕ) k.1
    (Option.casesOn (motive := fun _ => Option ℕ) k.2.2.1
      (Query.reply Query.Answer codes.2 (x.2.1,x.2.2,x.1,(k.2.1,k.2.2.2.1),k.2.2.2.2))
      (sp (x,k))) (fun _ => none)
  have step : Primrec₂ f :=
    Primrec.option_casesOn (g := fun _ (_ : A) => none) (.comp .fst .snd) ask (.const none)
  refine (Primrec.option_casesOn (g := fun t : Feed × Command L A => f t.1)
    Primrec.snd (.const none) (step.comp (.comp .fst .fst) .snd)).of_eq ?_
  rintro ⟨x,_|⟨_|a,s,_|k,h,z⟩⟩ <;> rfl

def replay (f : Play L A) (a : Command L A → Option ℕ) : ℕ → List ℕ :=
  Nat.rec [] fun _ hist => hist ++ (a (f hist)).toList

variable {f : Play L A} {a : Command L A → Option ℕ} {i : ℕ}

theorem replay_succ (n : ℕ) :
    replay f a (n+1) = replay f a n ++ (a (f (replay f a n))).toList := rfl

theorem replay_none (h : a (f []) = none) (n : ℕ) : replay f a n = [] := by
  induction n with
  | zero => rfl
  | succ n ih => rw [replay_succ,ih,h]; rfl

theorem replay_cons (h : a (f []) = some i) (n : ℕ) :
    replay f a (n+1) = i :: replay (fun hist => f (i :: hist)) a n := by
  induction n with
  | zero => rw [replay_succ]; change [] ++ (a (f [])).toList = _; rw [h]; rfl
  | succ n ih =>
    rw [replay_succ,ih,replay_succ (f := fun hist => f (i :: hist))]
    rfl

variable {X : Type} [Primcodable L] [Primcodable A] [Primcodable X]

/-- The same clock bounds the search for each answer and the number of
answers consumed. The controller itself is total computable. -/
def runStage (p : X → Play L A) (codes : Codes) (x : X × Feed) :=
  p x.1 (replay (p x.1) (answer codes x.2) x.2.2.2)

theorem runStage_comp {p : X → Play L A} (hp : Computable₂ p) (codes : Codes) :
    Computable (runStage p codes) := by
  let T := X × Feed
  let step := fun x : T => fun h : ℕ × List ℕ =>
    h.2 ++ (answer codes x.2 (p x.1 h.2)).toList
  have hist : Computable (fun z : T × ℕ × List ℕ => z.2.2) := .comp .snd .snd
  have arg : Computable (fun z : T × ℕ × List ℕ => z.1.1) := .comp .fst .fst
  have src : Computable (fun z : T × ℕ × List ℕ => z.1.2) := .comp .snd .fst
  have next := (answer_pr codes).to_comp.comp src (hp.comp arg hist)
  have hs : Computable₂ step :=
    Computable.list_append.comp hist (Primrec.optionToList.to_comp.comp next)
  have clock : Computable (fun x : T => x.2.2.2) := .comp .snd (.comp .snd .snd)
  have result := hp.comp .fst (Computable.nat_rec clock (.const []) hs)
  unfold runStage replay
  exact result

end LIS.Full.Dialogue
