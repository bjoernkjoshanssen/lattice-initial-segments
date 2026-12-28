module
public import LatticeInitialSegments.DiagramFactors

/-! An infinite test of the diagram machinery. After a push or replacement,
wait for the image of the first child, then commit precisely the new
suffix. No background oracle supplies a bound on this wait. -/
@[expose] public section
namespace LIS.Full.Diagram
open Guess Machine Encodable
set_option synthInstance.maxSize 2048

variable {gen : Switch.Description → Program} {p : Publication} {b : Book} {y : Word}
  {q other : Policy} {hp : Computable₂ q} {job : Job}
  {R : Test} {t u family : ℕ}

/-- The new image needed for one step of growth exists. It need not
have been computed yet at the time the switch returns. -/
def CanGrow (p : Publication) (b : Book) (w : Word) : Prop :=
  ∃ y, (p.parent b.2).Maps [0] y ∧ w <+: y ∧ w.length < y.length ∧ Aligned p b y

theorem Chain.grow (h : Chain gen b) (compiler : Switch.Compiles gen)
    (here : Aligned p b y) (root : (p.parent b.2).Maps [] y) : CanGrow p b y := by
  have one : (Switch.space (bits b.1)).Legal [0] := (Switch.space _).zero_mem 1
  have zero : (Switch.space (bits b.1)).Legal [] := (Switch.space _).zero_mem 0
  obtain ⟨v,seen⟩ := h.total compiler p one
  have l := (here b.1.length).1.1
  rw [bits_last _ le_rfl,route_last _ le_rfl] at l
  obtain ⟨_,laws⟩ := l
  have pre := (RowLog.Maps.order laws zero one root seen).mpr List.nil_prefix
  refine ⟨v,seen,pre,lt_of_not_ge fun bad => ?_,(h.joined compiler p).relocate here one seen⟩
  have back := (RowLog.Maps.order laws one zero seen root).mp (by rw [pre.eq_of_length_le bad])
  simp at back

theorem Finished.fresh (h : Finished R gen hp other job t u family)
    (compiler : Switch.Compiles gen) (old : Chain gen job.2.2)
    (flag : (returned gen (top (history q u))).2.1 = true) :
    CanGrow (publication hp) (returned gen (top (history q u))).2.2 (out q u) := by
  apply (h.chain old).grow compiler h.ready.positions
  obtain ⟨a,x,eq,hx,seen⟩ := h.saved
  rw [eq] at flag ⊢
  have go : resumeHere job.2.1 job.2.2 a = false := by simpa [next] using flag
  simp only [next,change,go,Bool.cond_false,h.same]
  exact (compiler.root (z := edge (bits job.2.2.1) a) hx).mpr seen

end LIS.Full.Diagram

namespace LIS.Full.Diagram.Pilot
open Guess Machine Encodable
set_option synthInstance.maxSize 2048

/-- Tags 0 and 1 belong to the scan and repair handlers. Tags 2 and 3
mean "still waiting for the child" and "start the next scan". -/
def note (n : ℕ) (b : Job) (w : Word) : Instruction :=
  ((0,[]),none,encode (n,encode b),[],w)

def grow (b : Job) : Policy := fun t x =>
  let l := view x.1.1 t b.2.2.2
  if 1 < l.length then note 3 b ((read l [0]).drop (stem (top x.2)).length)
  else note 2 b []

def resume (base : Program) (gen : Switch.Description → Program) (c : Program) : Policy :=
  fun t x =>
    let v := top x.2
    let k := TrialJump.key v
    let b := returned gen v
    if t = 0 then beginScan 0 c (first base)
    else if k.1 = 2 then grow (unpack k.2) t x
    else if k.1 = 3 then beginScan 0 c (unpack k.2)
    else bif b.2.1 then grow b t x else beginScan 0 c b

noncomputable def policy (base : Program) (gen : Switch.Description → Program)
    (e : ℕ) (c : Program) := serve 0 e c (resume base gen c)

variable {gen : Switch.Description → Program} {base c : Program} {e : ℕ}

theorem note_pr (n : ℕ) : Primrec₂ (note n) := by
  have a : Primrec (fun b : Job => encode (n,encode b)) :=
    Primrec.encode.comp ((Primrec.const n).pair Primrec.encode)
  exact (Primrec.const _).pair ((Primrec.const _).pair
    ((a.comp .fst).pair ((Primrec.const []).pair .snd)))

theorem grow_pr : Primrec₂ (fun b => fun z : ℕ × Config => grow b z.1 z.2) := by
  let T := Job × ℕ × Config
  have x : Primrec (fun z : T => z.2.2) := .comp .snd .snd
  have r : Primrec (fun z : T => z.1.2.2.2) := .comp .snd (.comp .snd (.comp .snd .fst))
  have l := view_pr.comp ((Primrec.fst.comp (.comp .fst x)).pair ((Primrec.fst.comp .snd).pair r))
  have s := stem_pr.comp (top_pr.comp (.comp .snd x))
  have w := Primrec.list_drop.comp (Primrec.list_length.comp s)
    (LIS.Full.read_pr.comp l (.const [0]))
  exact Primrec.ite (Primrec.nat_lt.comp (.const 1) (.comp .list_length l))
    ((note_pr 3).comp .fst w) ((note_pr 2).comp .fst (.const []))

theorem computable (hg : Primrec gen) : Computable₂ (policy base gen e c) := by
  apply serve_comp
  have a : Primrec (fun z : ℕ × Config => top z.2.2) := top_pr.comp (.comp .snd .snd)
  have k := TrialJump.key_pr.comp a
  have old := (unpack_pr (A := Job)).comp (.comp .snd k)
  have b := (returned_pr hg).comp a
  have h : Primrec₂ (resume base gen c) := Primrec.ite (Primrec.eq.comp .fst (.const 0))
    (.const _) (Primrec.ite (Primrec.eq.comp (.comp .fst k) (.const 2)) (grow_pr.comp old .id)
      (Primrec.ite (Primrec.eq.comp (.comp .fst k) (.const 3)) ((begin_pr _ _).comp old)
        (Primrec.cond (.comp .fst (.comp .snd b)) (grow_pr.comp b .id) ((begin_pr _ _).comp b))))
  exact h.to_comp

theorem start (base : Program) (gen : Switch.Description → Program) (e : ℕ) (c : Program) :
    policy base gen e c 0 (run (policy base gen e c) 0) = beginScan 0 c (first base) := by
  have empty : top (run (policy base gen e c) 0).2 = default := rfl
  have no : Repair.waiting 1 (default : Event) = false := by decide
  have off : fromScan 0 (default : Event) = false := by decide
  have neg : (default : Event).2 = none := rfl
  simp only [policy,serve] at empty ⊢
  simp [Repair.serve,TrialJump.serve,prepare,empty,no,off,neg,resume]

variable {t u : ℕ} {b : Job} {R : Test}
    {hp : Computable₂ (policy base gen e c)}

theorem control (h : Finished R gen hp (resume base gen c) b t u 1) :
    let p := policy base gen e c
    let d := returned gen (top (history p u))
    p u (run p u) = (bif d.2.1 then grow d u (run p u) else beginScan 0 c d) := by
  have pos : u ≠ 0 := (Nat.zero_le _ |>.trans_lt h.later).ne'
  dsimp only
  rw [h.control]
  have eq : (TrialJump.key (top (run (policy base gen e c) u).2)).1 = 1 := h.key
  simp [resume,pos,eq,history]

theorem after_note {x : Config} {n : ℕ} {w : Word}
    (pos : t ≠ 0) (hn : n = 2 ∨ n = 3)
    (h : top x.2 = (((none,([],Repair.active b.2.2.2)),encode (n,encode b),[],w),none)) :
    policy base gen e c t x = (if n = 2 then grow b t x else beginScan 0 c b) := by
  have eq : TrialJump.key (top x.2) = (n,encode b) := by simp only [TrialJump.key,h,unpack_encode]
  have neg : (top x.2).2 = none := by rw [h]
  have off : fromScan 0 (top x.2) = false := by simp [fromScan,pending,h]
  have no : Repair.waiting 1 (top x.2) = false := by
    rcases hn with rfl|rfl <;> simp [Repair.waiting,eq]
  rcases hn with rfl|rfl <;>
    simp [policy,serve,Repair.serve,TrialJump.serve,prepare,no,neg,off,resume,pos,eq]

/-- The wait uses only the current finite table. The witness stage in
`Maps` is used in this termination proof, never by the policy. -/
theorem growth {p : Policy} {h : Computable₂ p}
    (handler : ∀ {t : ℕ} {x : Config} {n : ℕ} {w : Word}, t ≠ 0 → (n = 2 ∨ n = 3) →
      top x.2 = (((none,([],Repair.active b.2.2.2)),encode (n,encode b),[],w),none) →
      p t x = (if n = 2 then grow b t x else beginScan 0 c b))
    (ready : Ready h b t) (ins : p t (run p t) = grow b t (run p t))
    (ok : CanGrow (publication h) b.2.2 (out p t)) :
    ∃ u > t, Ready h b u ∧ p u (run p u) = beginScan 0 c b ∧
      (out p t).length < (out p u).length := by
  obtain ⟨y,seen,pre,big,loc⟩ := ok
  let l := (publication h).parent b.2.2.2
  obtain ⟨s,_,bound,_⟩ := seen.later 0
  have bound' : 1 < (l.rows s).length := bound
  suffices ∀ k, s ≤ t+k → ∃ u > t, Ready h b u ∧ p u (run p u) = beginScan 0 c b ∧
      (out p t).length < (out p u).length from this s (Nat.le_add_left _ _)
  intro k
  induction k using Nat.strong_induction_on generalizing t with
  | ind k ih =>
    intro le
    have rows : view (run p t).1.1 t b.2.2.2 = l.rows t := (parent_rows h _ _).symm
    rw [grow] at ins
    dsimp only at ins
    rw [rows] at ins
    by_cases enough : 1 < (l.rows t).length
    · have same : read (l.rows t) [0] = y :=
        RowLog.Maps.unique (b := l) (x := [0]) ⟨t,enough,rfl⟩ seen
      rw [ite_eq_left enough,same] at ins
      obtain ⟨clean,reg,st,last⟩ := ordinary h ready.clean ins
      have eq : out p (t+1) = y := by
        change out p (t+1) = out p t ++ y.drop (out p t).length at st
        rw [st,show out p t ++ y.drop (out p t).length =
          y.take (out p t).length ++ y.drop (out p t).length from
            congrArg (· ++ y.drop (out p t).length) (List.prefix_iff_eq_take.mp pre),
          List.take_append_drop]
      refine ⟨t+1,Nat.lt_succ_self _,⟨clean,by rw [reg]; exact ready.pile,by rwa [eq]⟩,
        ?_,by rwa [eq]⟩
      rw [ready.pile] at last
      exact handler (Nat.succ_ne_zero t) (.inr rfl) last
    · have small : 0 < k := by
        by_contra! z
        exact enough (bound'.trans_le (l.inc (by omega : s ≤ t)).length_le)
      rw [ite_eq_right enough] at ins
      obtain ⟨clean,reg,st,last⟩ := ordinary h ready.clean ins
      rw [List.append_nil] at st
      rw [ready.pile] at last
      have again : Ready h b (t+1) :=
        ⟨clean,by rw [reg]; exact ready.pile,by rw [st]; exact ready.positions⟩
      have runAgain : p (t+1) (run p (t+1)) = grow b (t+1) (run p (t+1)) :=
        handler (Nat.succ_ne_zero t) (.inl rfl) last
      obtain ⟨u,gt,r,f,g⟩ := ih (k-1) (by omega) again runAgain (by rwa [st]) (by rwa [st])
        (by omega)
      exact ⟨u,by omega,r,f,by rwa [st] at g⟩

end LIS.Full.Diagram.Pilot
