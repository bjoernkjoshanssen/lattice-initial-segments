module
public import LatticeInitialSegments.LocalResolution

/-! A controller reads the finite list of positive replies since a request
began. A negative answer saves this list. On correction, append the witness
and run the same controller again. All replies are ordinary natural numbers. -/
@[expose] public section
namespace LIS.Full.Dialogue
open Encodable

/-- No command means wait for a revision. A return carries a result.
An unanswered question gives a stem and either a label or a delay and input. -/
abbrev Command (L A : Type) := Option (Option A × Word × Option L × ℕ × ℕ)
abbrev Play (L A : Type) := List ℕ → Command L A

variable {L A : Type}

def done (a : A) : Command L A := some (some a,[],none,0,0)
def split (s : Word) (l : L) : Command L A := some (none,s,some l,0,0)
def converge (s : Word) (h z : ℕ) : Command L A := some (none,s,none,h,z)

/-- The same code handles the original question and later resumption. -/
def ask {B : Type} [Primcodable B] [Inhabited B] (cmd : Command L A)
    (next : B → Play L A) (hist : List ℕ) : Command L A :=
  if hist = [] then cmd else next (unpack (hist.getD 0 0)) hist.tail

@[simp] theorem ask_nil {B : Type} [Primcodable B] [Inhabited B] (cmd : Command L A)
    (next : B → Play L A) : ask cmd next [] = cmd := by simp [ask]

@[simp] theorem ask_cons {B : Type} [Primcodable B] [Inhabited B] (cmd : Command L A)
    (next : B → Play L A) (b : B) (hist : List ℕ) :
    ask cmd next (encode b :: hist) = next b hist := by simp [ask]

section
variable [Primcodable L] [Primcodable A] {X B : Type} [Primcodable X] [Primcodable B]
    [Inhabited B]

theorem done_pr : Primrec (done (L := L) (A := A)) :=
  Primrec.option_some.comp ((Primrec.option_some.comp .id).pair (.const _))

theorem split_pr : Primrec₂ (split (L := L) (A := A)) :=
  Primrec.option_some.comp ((Primrec.const _).pair
    (Primrec.fst.pair ((Primrec.option_some.comp .snd).pair (.const _))))

theorem converge_pr : Primrec (fun x : Word × ℕ × ℕ => converge (A := A) (L := L) x.1 x.2.1 x.2.2) :=
  Primrec.option_some.comp ((Primrec.const _).pair
    (Primrec.fst.pair ((Primrec.const _).pair .snd)))

theorem ask_comp {cmd : X → Command L A} {next : X → B → Play L A}
    (c : Computable cmd) (n : Computable₂ (fun t : X × B => next t.1 t.2)) :
    Computable₂ (fun x : X => ask (cmd x) (next x)) := by
  change Computable (fun t : X × List ℕ => ask (cmd t.1) (next t.1) t.2)
  change Computable (fun t : (X × B) × List ℕ => next t.1.1 t.1.2 t.2) at n
  have test : PrimrecPred (fun t : X × List ℕ => t.2 = []) := Primrec.eq.comp .snd (.const [])
  have r : Computable (fun t : X × List ℕ => (unpack (t.2.getD 0 0) : B)) :=
    unpack_pr.to_comp.comp ((Primrec.list_getD 0).to_comp.comp .snd (.const 0))
  refine (Computable.cond test.decide.to_comp (c.comp .fst)
    (n.comp ((Computable.fst.pair r).pair (Primrec.list_tail.to_comp.comp .snd)))).of_eq ?_
  intro t
  simp only [ask]
  split <;> simp_all

end

variable [Lattice L] [BoundedOrder L] [Finite L] [Nontrivial L]
  {d : ℕ} (P : Code.Presentation L d)

/-- Correctness of one *specified* function on all prefixes of all possible
positive transcripts. A return consumes exactly the indicated number of
replies. An inconsistent transcript has no obligations. Negative outcomes
still have the interpretation of
`Protocol`. The empty words supplied in the erasure proof below are unused
witness metadata. Real corrections can carry arbitrary published prefixes. -/
inductive Drives (o : Word) (k : L) (R : Evidence → A → Prop) :
    Play L A → ℕ → (Evidence → Prop) → Prop where
  | done {f C} (a : A) (out : f [] = Dialogue.done a) (ok : ∀ E, C E → R E a) :
      Drives o k R f 0 C
  | impossible {f n C} (no : ∀ E, ¬ C E) : Drives o k R f n C
  | wait {f n C} (out : f [] = none) (refuted : ∀ E, C E → ¬ Respects P o k E) :
      Drives o k R f n C
  | split {f n C} (s : Word) (l : L) (out : f [] = Dialogue.split s l)
      (pre : o <+: s) (hs : (product P).Legal s) (lt : l < k) (room : 2 ≤ s.length)
      (yes : ∀ u v z a b (x y : Word), Tail P s.length 2 u → Tail P s.length 2 v →
        P.unionTable.project l u = P.unionTable.project l v → a ≠ b →
        Drives o k R (fun h => f (encode (z,(u,a,x),v,b,y) :: h)) n
          (fun E => C E ∧ E.holds (s ++ u) z a ∧ E.holds (s ++ v) z b)) :
      Drives o k R f (n+1) C
  | converge {f n C} (s : Word) (h z : ℕ) (out : f [] = Dialogue.converge s h z)
      (pre : o <+: s) (hs : (product P).Legal s) (le : h ≤ 1) (room : h ≤ s.length)
      (yes : ∀ w a (x : Word), Tail P s.length h w →
        Drives o k R (fun t => f (encode (w,a,x) :: t)) n
          (fun E => C E ∧ E.holds (s ++ w) z a)) :
      Drives o k R f (n+1) C

variable {P} {o : Word} {k : L} {R : Evidence → A → Prop} {f : Play L A}
  {n : ℕ} {C : Evidence → Prop}

theorem Drives.erase (h : Drives P o k R f n C) : Protocol P o k R n C := by
  induction h with
  | done a _ ok => exact .done a ok
  | impossible no => exact .wait fun E h => (no E h).elim
  | wait _ no => exact .wait no
  | split s l _ p hs lt room _ ih =>
    exact .split s l p hs lt room fun u v z a b => ih u v z a b [] []
  | converge s h z _ p hs le room _ ih =>
    exact .converge s h z p hs le room fun w a => ih w a []

theorem Drives.weaken {D : Evidence → Prop} (h : Drives P o k R f n C)
    (le : ∀ E, D E → C E) : Drives P o k R f n D := by
  induction h generalizing D with
  | done a out ok => exact .done a out fun _ e => ok _ (le _ e)
  | impossible no => exact .impossible fun E e => no E (le E e)
  | wait out no => exact .wait out fun _ e => no _ (le _ e)
  | split s l out p hs lt room _ ih =>
    exact .split s l out p hs lt room fun u v z a b x y hu hv eq ne =>
      ih u v z a b x y hu hv eq ne fun _ e => ⟨le _ e.1,e.2⟩
  | converge s h z out p hs l room _ ih =>
    exact .converge s h z out p hs l room fun w a x hw =>
      ih w a x hw fun _ e => ⟨le _ e.1,e.2⟩

/-- The common suffix followed by the three interior values. -/
abbrev Interior := Word × ℕ × ℕ × ℕ
abbrev Vertices := Word × Word × Word

def middle (h z : ℕ) (v : Vertices) (go : Interior → Play L A) : Play L A :=
  ask (converge v.1 h z) fun a : Query.Answer =>
  ask (converge (v.2.1 ++ a.1) h z) fun b : Query.Answer =>
  ask (converge (v.2.2 ++ (a.1 ++ b.1)) h z) fun c : Query.Answer =>
  go ((a.1 ++ b.1) ++ c.1,a.2.1,b.2.1,c.2.1)

omit [Lattice L] [BoundedOrder L] [Finite L] [Nontrivial L] in
theorem middle_comp [Primcodable L] [Primcodable A] {X : Type} [Primcodable X]
    {h z : X → ℕ} {v : X → Vertices} {go : X → Interior → Play L A}
    (ch : Computable h) (cz : Computable z) (cv : Computable v)
    (cg : Computable (fun t : (X × Interior) × List ℕ => go t.1.1 t.1.2 t.2)) :
    Computable₂ (fun x : X => middle (h x) (z x) (v x) (go x)) := by
  have l : Computable (fun t : X × Query.Answer => t.1) := Computable.fst
  have a₁ : Computable (fun t : X × Query.Answer => t.2.1) := Computable.fst.comp Computable.snd
  have ll : Computable (fun t : (X × Query.Answer) × Query.Answer => t.1.1) :=
    Computable.fst.comp Computable.fst
  have ab : Computable (fun t : (X × Query.Answer) × Query.Answer => t.1.2.1 ++ t.2.1) :=
    Computable.list_append.comp (a₁.comp Computable.fst) (Computable.fst.comp Computable.snd)
  have v₂ := Computable.fst.comp (Computable.snd.comp cv)
  have v₃ := Computable.snd.comp (Computable.snd.comp cv)
  have cq := (converge_pr (L := L) (A := A)).to_comp
  have c₁ := cq.comp ((Computable.fst.comp cv).pair (ch.pair cz))
  have c₂ := cq.comp ((Computable.list_append.comp (v₂.comp l) a₁).pair ((ch.comp l).pair (cz.comp l)))
  have c₃ := cq.comp ((Computable.list_append.comp (v₃.comp ll) ab).pair ((ch.comp ll).pair (cz.comp ll)))
  let T := (((X × Query.Answer) × Query.Answer) × Query.Answer) × List ℕ
  have a : Computable (fun t : T => t.1.1.1.2) := .comp .snd (.comp .fst (.comp .fst .fst))
  have b : Computable (fun t : T => t.1.1.2) := .comp .snd (.comp .fst .fst)
  have c : Computable (fun t : T => t.1.2) := .comp .snd .fst
  have x : Computable (fun t : T => t.1.1.1.1) := .comp .fst (.comp .fst (.comp .fst .fst))
  have s := Computable.list_append.comp (Computable.list_append.comp
    (Computable.fst.comp a) (Computable.fst.comp b)) (Computable.fst.comp c)
  have value : Computable (fun r : Query.Answer => r.2.1) := .comp .fst .snd
  have c₄ := cg.comp ((x.pair (s.pair ((value.comp a).pair
    ((value.comp b).pair (value.comp c))))).pair .snd)

  unfold middle
  refine ask_comp (B := Query.Answer) c₁ ?_
  refine ask_comp (B := Query.Answer) c₂ ?_
  refine ask_comp (B := Query.Answer) c₃ ?_
  exact c₄

theorem drives_middle {x y w : Word} {m h : ℕ} {go : Interior → Play L A}
    (z : ℕ) (le : h ≤ 1) (room : h ≤ m)
    (hx : (product P).Legal x) (hy : (product P).Legal y) (hw : (product P).Legal w)
    (px : o <+: x) (py : o <+: y) (pw : o <+: w)
    (lx : x.length = m) (ly : y.length = m) (lw : w.length = m)
    (cont : ∀ v a b c, Tail P m h v → Drives P o k R (go (v,a,b,c)) n (fun E => C E ∧
      E.holds (x ++ v) z a ∧ E.holds (y ++ v) z b ∧ E.holds (w ++ v) z c)) :
    Drives P o k R (middle h z (x,y,w) go) (n+3) C := by
  unfold middle
  apply Drives.converge x h z (ask_nil _ _) px hx le (by omega)
  intro u a i hu
  simp only [ask_cons]
  rw [lx] at hu
  apply Drives.converge (y ++ u) h z (ask_nil _ _) (py.trans (List.prefix_append _ _))
    (Tail.legal hy (by rwa [ly])) le (by rw [List.length_append]; omega)
  intro v b j hv
  simp only [ask_cons]
  rw [List.length_append,ly] at hv
  have huv := hu.append hv
  apply Drives.converge (w ++ (u ++ v)) h z (ask_nil _ _) (pw.trans (List.prefix_append _ _))
    (Tail.legal hw (by rwa [lw])) le (by rw [List.length_append]; omega)
  intro t c l ht
  simp only [ask_cons]
  rw [List.length_append,lw] at ht
  apply (cont _ a b c (huv.append ht)).weaken
  rintro E ⟨⟨⟨e,f⟩,g⟩,i⟩
  refine ⟨e,?_,?_,?_⟩
  · simpa only [List.append_assoc] using E.mono (List.prefix_append _ (v ++ t)) f
  · simpa only [List.append_assoc] using E.mono (List.prefix_append _ t) g
  · simpa only [List.append_assoc] using i

end LIS.Full.Dialogue
