module
public import LatticeInitialSegments.RoomStack

/-! The final instruction appends exactly the missing suffix. On an
interruption the policy reads the target and remaining chain out of
the refusal. On success the choice belongs to the caller. -/
@[expose] public section
namespace LIS.Full.Splitting.Cover
open Guess Machine Encodable
set_option synthInstance.maxSize 4096

theorem notice_pr : Primrec notice := unpack_pr
theorem rest_pr : Primrec rest :=
  Primrec.fst.comp ((unpack_pr (A := Resume)).comp
    (.comp .fst (.comp .snd (.comp .fst notice_pr))))

theorem target_pr : Primrec target :=
  Primrec.list_append.comp
    (.comp .snd (.comp .fst (.comp .snd (.comp .snd (.comp .snd (.comp .fst notice_pr))))))
    (.comp .fst (.comp .snd notice_pr))

noncomputable def commit (j : ℕ) (b : Reply) (f : Chain) (x : Word) (z : Config) : Instruction :=
  ((0,[]),none,encode (j+6,encode b),[],(physical z.1.1 f x).drop (stem (top z.2)).length)

theorem commit_comp (j : ℕ) : Computable (fun z : Reply × Chain × Word × Config =>
    commit j z.1 z.2.1 z.2.2.1 z.2.2.2) := by
  let T := Reply × Chain × Word × Config
  have c : Primrec (fun z : T => z.2.2.2) := .comp .snd (.comp .snd .snd)
  have val := physical_comp.comp ((Computable.fst.comp (.comp .fst c.to_comp)).pair
    ((Computable.fst.comp .snd).pair (.comp .fst (.comp .snd .snd))))
  have len := Primrec.list_length.comp (stem_pr.comp (top_pr.comp (.comp .snd c)))
  have key := Primrec.encode.comp ((Primrec.const (j+6)).pair
    (Primrec.encode.comp (Primrec.fst (α := Reply) (β := Chain × Word × Config))))
  exact (Computable.const _).pair ((Computable.const _).pair (key.to_comp.pair
    ((Computable.const _).pair (Primrec.list_drop.to_comp.comp len.to_comp val))))

def reply (z : Config) : Reply := unpack (TrialJump.key (top z.2)).2

theorem reply_pr : Primrec reply :=
  unpack_pr.comp (.comp .snd (TrialJump.key_pr.comp (top_pr.comp .snd)))

noncomputable def recover (j : ℕ) (other : Policy) : Policy := fun t z =>
  let b := reply z
  let c := b.2.getD 0
  if (TrialJump.key (top z.2)).1 = j+4 ∧ b.2.isSome = true then
    commit j b (rest c) (target c) z
  else other t z

theorem recover_comp (j : ℕ) {other : Policy} (h : Computable₂ other) :
    Computable₂ (recover j other) := by
  let T := ℕ × Config
  have b : Primrec (fun z : T => reply z.2) := reply_pr.comp .snd
  have c := Primrec.option_getD.comp (Primrec.snd.comp b) (.const 0)
  have k := TrialJump.key_pr.comp (top_pr.comp (.comp .snd (Primrec.snd (α := ℕ) (β := Config))))
  have test := (Primrec.eq.comp (Primrec.fst.comp k) (.const (j+4))).and
    (Primrec.eq.comp (Primrec.option_isSome.comp (.comp .snd b)) (.const true))
  have ok := (commit_comp j).comp
    (b.pair ((rest_pr.comp c).pair ((target_pr.comp c).pair .snd))).to_comp
  refine (Computable.cond test.decide.to_comp ok
    (show Computable (fun z : T => other z.1 z.2) from h)).of_eq ?_
  intro z
  simp [recover,Bool.cond_eq_ite]

noncomputable def serve (M : Engine) (j : ℕ) (other : Policy) :=
  policy M j (recover j other)

theorem serve_comp (M : Engine) (j : ℕ) {other : Policy} (h : Computable₂ other) :
    Computable₂ (serve M j other) := policy_comp _ _ _ (recover_comp j h)

variable {p : Policy} {hp : Computable₂ p} {M : Engine} {j t c : ℕ}
  {b : Reply} {f : Chain} {o : Node} {x : Word}

def Recovers (j : ℕ) (p : Policy) :=
  ∀ t z (caller c : ℕ), TrialJump.key (top z.2) = (j+4,encode ((caller,some c) : Reply)) →
    p t z = commit j (caller,some c) (rest c) (target c) z

theorem recovers (M : Engine) (j : ℕ) (other : Policy) :
    Recovers j (serve M j other) := by
  intro t z caller c k
  rw [serve,deliver _ _ _ k,recover,reply,k]
  simp only [unpack_encode]
  simp

theorem Recovers.protect (a : Recovers j p) (T : TreeTest) :
    Recovers j (T.protect j p) :=
  fun t z caller c key => T.pass j (a t z caller c key) (Nat.zero_ne_add_one 3)

theorem passes (M : Engine) (j : ℕ) (other : Policy) {z : Config} {caller : ℕ}
    (k : TrialJump.key (top z.2) = (j+4,encode ((caller,none) : Reply))) :
    serve M j other t z = other t z := by
  rw [serve,deliver _ _ _ k,recover,reply,k]
  simp only [unpack_encode]
  simp

structure Position (hp : Computable₂ p) (t : ℕ) (f : Chain) (o : Node) (x : Word) : Prop where
  clean : (Machine.watch (publication hp)).Sound (history p t)
  pile : (Machine.run p t).1.2 = ([],active f)
  ready : Ready hp t f o x
  aligned : out p t = image p t f x

theorem Ready.commit (h : Ready hp t f o x)
    (pre : out p t <+: image p t f x)
    (first : At hp t [] (active f) (commit j b f x (Machine.run p t))) :
    Position hp (t+1) f o x ∧ out p (t+1) = image p t f x ∧
    TrialJump.key (top (history p (t+1))) = (j+6,encode b) := by
  obtain ⟨clean,reg,same,key⟩ := ordinary hp first.clean (first.next.eq (Nat.zero_ne_add_one 3))
  have written : out p (t+1) = image p t f x := by
    obtain ⟨s,e⟩ := pre
    change out p (t+1) = out p t ++ (image p t f x).drop (out p t).length at same
    rw [same,← e,List.drop_left]
  exact ⟨⟨clean,by rw [reg]; exact first.pile,h.later (Nat.le_succ t),
    written.trans (h.stable (Nat.le_succ t)).symm⟩,written,by rw [key,TrialJump.key]; exact unpack_encode _⟩

/-- A caller can choose any covered extension after success. A strict
extension of the source word gives strict physical growth. -/
theorem Position.choose {y : Word} {n : ℕ} (atX : Position hp t f o x)
    (grant : Grant hp t f o x n) (hy : (Switch.space o).Legal y) (pre : x <+: y)
    (bound : y.length ≤ n)
    (next : p t (Machine.run p t) = commit j b f y (Machine.run p t)) :
    Position hp (t+1) f o y ∧ (x ≠ y → (out p t).length < (out p (t+1)).length) ∧
      TrialJump.key (top (history p (t+1))) = (j+6,encode b) := by
  have h := grant hy pre bound
  obtain ⟨preImage,inj⟩ := h.order pre
  obtain ⟨pos,eq,key⟩ := h.commit (by rw [atX.aligned]; exact preImage)
    ⟨atX.clean,atX.pile,fun _ => next⟩
  refine ⟨pos,?_,key⟩
  rw [atX.aligned,eq]
  exact fun ne => lt_of_not_ge fun le => ne (inj (preImage.eq_of_length_le le))

end LIS.Full.Splitting.Cover
