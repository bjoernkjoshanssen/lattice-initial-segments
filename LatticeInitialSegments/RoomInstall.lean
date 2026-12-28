module
public import LatticeInitialSegments.RoomCapture

/-! The entry sequence of a splitting attempt. Allocate one fresh
identifier, enter it and publish just the empty image of the root.
All three instructions are ordinary, so there is no revision between
them when entry is sound. -/
@[expose] public section
namespace LIS.Full.Splitting.Cover
open Guess Machine Encodable
set_option synthInstance.maxSize 4096

def root : List Rows := [[([],[])]]
def allocate (j caller : ℕ) (o : Node) := note (1,[]) (j+7) (encode (o,caller))
def seed (j caller : ℕ) :=
  note (3,[]) (j+3) (encode (((caller,none) : Reply),[root]))

def mount (j : ℕ) (other : Policy) : Policy := fun t z =>
  let k := TrialJump.key (top z.2)
  if k.1 = j+7 then seed j (unpack k.2 : Node × ℕ).2 else other t z

theorem allocate_pr (j : ℕ) : Primrec₂ (allocate j) :=
  (note_pr _).comp (.const _) (Primrec.encode.comp (Primrec.snd.pair .fst))

theorem declared_allocate (j caller : ℕ) (o : Node) : declared (allocate j caller o) = o := by
  simp only [declared,allocate,note,unpack_encode]

theorem seed_pr (j : ℕ) : Primrec (seed j) :=
  (note_pr _).comp (.const _) (Primrec.encode.comp
    ((Primrec.id.pair (.const (none : Option ℕ))).pair (.const [root])))

theorem mount_comp (j : ℕ) {other : Policy} (h : Computable₂ other) :
    Computable₂ (mount j other) := by
  have k := TrialJump.key_pr.comp (top_pr.comp (.comp .snd (Primrec.snd (α := ℕ) (β := Config))))
  refine (Computable.cond (Primrec.eq.comp (Primrec.fst.comp k) (.const (j+7))).decide.to_comp
    ((seed_pr j).comp (.comp .snd ((unpack_pr (A := Node × ℕ)).comp (.comp .snd k)))).to_comp
    (show Computable (fun z : ℕ × Config => other z.1 z.2) from h)).of_eq ?_
  intro z
  simp only [mount,Bool.cond_eq_ite,decide_eq_true_eq]

variable {p : Policy} {hp : Computable₂ p} {M : Engine} {j t caller : ℕ}
  {f : Chain} {o : Node} {ids : List ℕ}

def Mounts (j : ℕ) (p : Policy) :=
  ∀ t z (o : Node) (c : ℕ), TrialJump.key (top z.2) = (j+7,encode (o,c)) → p t z = seed j c

theorem mounts (M : Engine) (j : ℕ) (other : Policy) :
    Mounts j (serve M j (mount j other)) := by
  intro t z o c e
  simp only [serve,policy,Engine.serve,drive,recover,mount,e,unpack_encode]
  simp

theorem Mounts.protect (h : Mounts j p) (T : TreeTest) : Mounts j (T.protect j p) :=
  fun t z o c e => T.pass j (h t z o c e) (by change 3 ≠ 4; decide)

variable {o : Node}

def fresh (p : Policy) (t : ℕ) := (run p t).1.1.length

theorem At.allocate (a : At hp t [] ids (Cover.allocate j caller o))
    (B : Mounts j p) :
    owner p (t+4) (fresh p t) = o ∧
    out p (t+1) = out p t ∧ (publication hp).rows (fresh p t) (t+1) = [] ∧
    At hp (t+1) [] (fresh p t :: ids) (seed j caller) := by
  obtain ⟨clean,reg,same,key⟩ := a.step
  have changeReg : (run p (t+1)).1 =
      ((run p t).1.1 ++ [[]],[],fresh p t :: ids) := by
    rw [reg]
    change install (run p t).1 = _
    rw [install,a.pile]
    rfl
  have inc : (run p t).1.1.length < (run p (t+1)).1.1.length := by
    rw [changeReg]
    simp
  have name : owner p (t+4) (fresh p t) = o := by
    unfold fresh
    rw [owner_stable inc (show t+1 ≤ t+4 by omega),owner_new inc,
      a.next.eq (by change 1 ≠ 4; decide),declared_allocate]
  refine ⟨name,same,?_,clean,by rw [changeReg],fun _ => B _ _ _ _ key⟩
  change logs (run p (t+1)).1.1 (fresh p t) = []
  rw [changeReg,logs_install]
  exact ((publication hp).reachable t).safe.unused _ le_rfl

theorem At.seed {i : ℕ} (a : At hp t [] (i :: ids) (Cover.seed j caller))
    (empty : (publication hp).rows i t = []) (H : Handler M j p) :
    out p (t+1) = out p t ∧
    At hp (t+1) [(i,[])] ids (returning j (caller,none) [root]) := by
  obtain ⟨clean,reg,same,key⟩ := a.step
  refine ⟨same,clean,?_,H.ascend _ _ _ _ key⟩
  rw [reg]
  change (Machine.enter (run p t).1).2 = _
  rw [Machine.enter,a.pile]
  change ([(i,(publication hp).rows i t)],ids) = _
  rw [empty]

theorem At.newWriter (a : At hp t [] ids (Cover.allocate j caller o))
    (H : Handler M j p) (B : Mounts j p) :
    owner p (t+4) (fresh p t) = o ∧ out p (t+4) = out p t ∧ (publication hp).rows (fresh p t) (t+4) = root ∧
    (Machine.watch (publication hp)).Sound (history p (t+4)) ∧
    (run p (t+4)).1.2 = ([],fresh p t :: ids) ∧
    TrialJump.key (top (history p (t+4))) = (j+4,encode ((caller,none) : Reply)) := by
  obtain ⟨name,eq1,empty,entered⟩ := a.allocate B
  obtain ⟨eq2,up⟩ := entered.seed empty H
  obtain ⟨eq3,written,last⟩ := At.publish (rows := root) (l := []) (w := [])
    (b := (caller,none)) List.nil_prefix (root_good ((Switch.space _).zero_mem 0)) up H
  obtain ⟨clean,pile,eq4,key⟩ := last.delivered
  have same := last.step (op := (0,[])) (n := j+4) (v := encode ((caller,none) : Reply))
  refine ⟨name,eq4.trans (eq3.trans (eq2.trans eq1)),?_,clean,pile,key⟩
  change logs (run p (t+3+1)).1.1 (fresh p t) = root
  rw [same.2.1]
  exact written

end LIS.Full.Splitting.Cover
