module
public import Mathlib.Data.List.Perm.Basic
public import Mathlib.Data.List.Nodup
public import Mathlib.Data.Nat.Basic

/-! Safety of nested requests in the full approximation.

Project the control state to its growing layers. A layer has a permanent identifier
and an immutable list of published levels. Entering a recursive request saves the
actual list, even if an earlier speculative history had already grown the layer.
Publishing uses this saved list, with *no* freshness check in the transition rule.
We prove that this cannot overwrite any intervening publication.

A negative answer saves the entire continuation and removes all unfinished
writers from current use. An arbitrary older checkpoint may be restored, dropping
every more recent one. Neither the log nor the identifier counter rolls back. -/
@[expose] public section
namespace LIS.Full

variable {α : Type}

/-- One identifier per growing layer, one list of published rows per identifier. -/
abbrev Log (α : Type) := ℕ → List α

structure Writer (α : Type) where
  key : ℕ
  base : List α

structure Control (α : Type) where
  /-- Innermost call first, followed by its waiting callers. -/
  pending : List (Writer α)
  /-- Layers still available to call, youngest first. -/
  available : List ℕ

def Control.keys (c : Control α) := c.pending.map Writer.key ++ c.available

structure State (α : Type) where
  fresh : ℕ
  log : Log α
  now : Control α
  /-- Most recently suspended continuation first. -/
  saved : List (Control α)

def State.start : State α := ⟨0,fun _ => [],⟨[],[]⟩,[]⟩

def Writer.publish (r : Writer α) (l : Log α) (batch : List α) : Log α :=
  fun i => if i = r.key then r.base ++ batch else l i

/-- Control-only work stutters. Installation and ordinary retirement happen
between batches. A negative answer can occur at any recursion depth. -/
inductive Step : State α → State α → Prop where
  | idle {s} : Step s s
  | install {n l a h} : Step ⟨n,l,⟨[],a⟩,h⟩ ⟨n+1,l,⟨[],n :: a⟩,h⟩
  | retire {n l i a h} : Step ⟨n,l,⟨[],i :: a⟩,h⟩ ⟨n,l,⟨[],a⟩,h⟩
  | enter {n l p i a h} :
      Step ⟨n,l,⟨p,i :: a⟩,h⟩ ⟨n,l,⟨⟨i,l i⟩ :: p,a⟩,h⟩
  | publish {n l p a h} {r : Writer α} (batch : List α) :
      Step ⟨n,l,⟨r :: p,a⟩,h⟩ ⟨n,r.publish l batch,⟨p,r.key :: a⟩,h⟩
  | suspend {n l p a h} :
      Step ⟨n,l,⟨p,a⟩,h⟩ ⟨n,l,⟨[],a⟩,⟨p,a⟩ :: h⟩
  | restore {n l c d h} (newer : List (Control α)) :
      Step ⟨n,l,c,newer ++ d :: h⟩ ⟨n,l,d,h⟩

namespace Control

structure Valid (n : ℕ) (l : Log α) (c : Control α) : Prop where
  unique : c.keys.Nodup
  issued : ∀ i ∈ c.keys, i < n
  ready : ∀ r ∈ c.pending, l r.key = r.base

/-- Even a layer available for future calls cannot be a suspended writer. -/
def Avoids (c d : Control α) := ∀ r ∈ d.pending, r.key ∉ c.keys

theorem key_mem {c : Control α} {r : Writer α} (e : r ∈ c.pending) :
    r.key ∈ c.keys := List.mem_append.mpr (.inl (List.mem_map.mpr ⟨r,e,rfl⟩))

theorem valid_tail {n : ℕ} {l : Log α} {p : List (Writer α)} {a : List ℕ}
    (v : Valid n l ⟨p,a⟩) : Valid n l ⟨[],a⟩ := by
  refine ⟨(List.nodup_append.mp v.unique).2.1,?_,by simp⟩
  exact fun i e => v.issued i (List.mem_append_right _ e)

theorem avoids_tail {n : ℕ} {l : Log α} {p : List (Writer α)} {a : List ℕ}
    (v : Valid n l ⟨p,a⟩) : Avoids ⟨[],a⟩ ⟨p,a⟩ := by
  intro r hr h
  exact (List.nodup_append.mp v.unique).2.2 _ (List.mem_map.mpr ⟨r,hr,rfl⟩) _ h rfl

end Control

namespace State

structure Safe (s : State α) : Prop where
  unused : ∀ i ≥ s.fresh, s.log i = []
  valid : ∀ c ∈ s.now :: s.saved, c.Valid s.fresh s.log
  isolated : (s.now :: s.saved).Pairwise Control.Avoids

theorem start_safe : Safe (start : State α) := by
  refine ⟨fun _ _ => rfl,?_,by simp [start]⟩
  simp only [start,List.mem_singleton]
  rintro c rfl
  exact ⟨List.nodup_nil,by simp [Control.keys],by simp⟩

variable {s t : State α}

namespace Safe

theorem current (h : s.Safe) : s.now.Valid s.fresh s.log := h.valid _ List.mem_cons_self

theorem archived (h : s.Safe) {c : Control α} (e : c ∈ s.saved) :
    c.Valid s.fresh s.log := h.valid c (List.mem_cons_of_mem _ e)

theorem frozen (h : s.Safe) {c : Control α} (e : c ∈ s.saved)
    {r : Writer α} (hr : r ∈ c.pending) :
    r.key ∉ s.now.keys ∧ s.log r.key = r.base :=
  ⟨(List.pairwise_cons.mp h.isolated).1 _ e _ hr,(h.archived e).ready _ hr⟩

/-- On changing the current control, older snapshots only need protection for
their pending writers. Their available layers are allowed to grow. -/
private theorem change (h : s.Safe) {n : ℕ} {l : Log α} {c : Control α}
    (inc : s.fresh ≤ n) (v : c.Valid n l)
    (keys : ∀ i ∈ c.keys, i ∈ s.now.keys ∨ s.fresh ≤ i)
    (writes : ∀ i, i ∉ s.now.keys → l i = s.log i) :
    Safe ⟨n,l,c,s.saved⟩ := by
  constructor
  · intro i hi
    exact (writes i (fun e => (h.current.issued i e).not_ge (Nat.le_trans inc hi))).trans
      (h.unused i (Nat.le_trans inc hi))
  · intro d hd
    rcases List.mem_cons.mp hd with rfl | e
    · exact v
    have g := h.archived e
    refine ⟨g.unique,fun i hi => lt_of_lt_of_le (g.issued i hi) inc,?_⟩
    intro r hr
    obtain ⟨notHere,eq⟩ := h.frozen e hr
    exact (writes _ notHere).trans eq
  · refine List.pairwise_cons.mpr ⟨?_,(List.pairwise_cons.mp h.isolated).2⟩
    intro d e r hr hi
    exact (keys _ hi).elim (h.frozen e hr).1
      ((h.archived e).issued _ (Control.key_mem hr)).not_ge

end Safe
end State

namespace Step
variable {s t : State α}

theorem preserves (move : Step s t) (h : s.Safe) : t.Safe := by
  have v := h.current
  cases move with
  | idle => exact h
  | @install n l a hist =>
    refine h.change (Nat.le_succ _) ⟨?_,?_,by simp⟩ ?_ (fun _ _ => rfl)
    · exact List.nodup_cons.mpr ⟨fun hi => Nat.lt_irrefl n (v.issued _ hi),v.unique⟩
    · intro i hi
      rcases List.mem_cons.mp hi with rfl | e
      · exact Nat.lt_succ_self _
      · exact Nat.lt_succ_of_lt (v.issued i e)
    · intro i hi
      rcases List.mem_cons.mp hi with rfl | e
      · exact .inr le_rfl
      · exact .inl e
  | retire =>
    refine h.change le_rfl ⟨(List.nodup_cons.mp v.unique).2,?_,by simp⟩ ?_ (fun _ _ => rfl)
    · exact fun i hi => v.issued i (List.mem_cons_of_mem _ hi)
    · exact fun i hi => .inl (List.mem_cons_of_mem _ hi)
  | @enter n l p i a hist =>
    have perm : (p.map Writer.key ++ i :: a).Perm (i :: (p.map Writer.key ++ a)) :=
      List.perm_middle
    refine h.change le_rfl ⟨perm.nodup_iff.mp v.unique,?_,?_⟩ ?_ (fun _ _ => rfl)
    · exact fun j hj => v.issued j (perm.mem_iff.mpr hj)
    · intro r hr
      rcases List.mem_cons.mp hr with rfl | e
      · rfl
      · exact v.ready r e
    · exact fun _ hi => .inl (perm.mem_iff.mpr hi)
  | @publish n l p a hist r batch =>
    have perm : (p.map Writer.key ++ r.key :: a).Perm (r.key :: (p.map Writer.key ++ a)) :=
      List.perm_middle
    refine h.change le_rfl ⟨perm.nodup_iff.mpr v.unique,?_,?_⟩ ?_ ?_
    · exact fun j hj => v.issued j (perm.mem_iff.mp hj)
    · intro w hw
      have ne : w.key ≠ r.key := by
        intro eq
        exact (List.nodup_cons.mp v.unique).1
          (List.mem_append.mpr (.inl (List.mem_map.mpr ⟨w,hw,eq⟩)))
      exact (ite_eq_right ne).trans (v.ready w (List.mem_cons_of_mem _ hw))
    · exact fun _ hi => .inl (perm.mem_iff.mp hi)
    · intro j hj
      exact ite_eq_right (fun eq => hj (List.mem_cons.mpr (.inl eq)))
  | suspend =>
    refine ⟨h.unused,?_,List.pairwise_cons.mpr ⟨?_,h.isolated⟩⟩
    · intro c hc
      rcases List.mem_cons.mp hc with rfl | e
      · exact Control.valid_tail v
      · exact h.valid c e
    · intro c hc
      rcases List.mem_cons.mp hc with rfl | e
      · exact Control.avoids_tail v
      · exact fun r hr hi => (h.frozen e hr).1 (List.mem_append_right _ hi)
  | @restore n l c d hist newer =>
    refine ⟨h.unused,fun _ e => h.archived (List.mem_append_right newer e),?_⟩
    exact (List.pairwise_append.mp (List.pairwise_cons.mp h.isolated).2).2.1

/-- Publishing a saved base with its new batch always extends the *actual*
current log. In particular the model does not reject stale commits by fiat. -/
theorem extends_log (move : Step s t) (h : s.Safe) (i : ℕ) : s.log i <+: t.log i := by
  cases move with
  | @publish n l p a hist r batch =>
    change l i <+: r.publish l batch i
    unfold Writer.publish
    split
    · rename_i eq
      subst i
      have e : l r.key = r.base := h.current.ready r List.mem_cons_self
      rw [e]
      exact List.prefix_append _ _
    · exact List.prefix_refl _
  | _ => exact List.prefix_refl _

end Step

namespace State
abbrev Reachable (s : State α) := Relation.ReflTransGen Step start s

theorem Reachable.safe {s : State α} (run : s.Reachable) : s.Safe := by
  induction run with
  | refl => exact start_safe
  | tail _ step ih => exact step.preserves ih

/-- No old finite evaluation ever has to be withdrawn. -/
theorem Reachable.prefix {s t : State α} (hs : s.Reachable)
    (run : Relation.ReflTransGen Step s t) (i : ℕ) : s.log i <+: t.log i := by
  induction run with
  | refl => exact List.prefix_refl _
  | tail prior step ih => exact ih.trans (step.extends_log (Reachable.safe (hs.trans prior)) i)

/-- At an arbitrary revision, every interrupted writer still has the exact
published rows (and hence the exact height) it started with. -/
theorem Reachable.resume {n : ℕ} {l : Log α} {c d : Control α}
    {newer older : List (Control α)}
    (run : Reachable ⟨n,l,c,newer ++ d :: older⟩) :
    ∀ r ∈ d.pending, l r.key = r.base := by
  have h := run.safe
  exact (h.archived (List.mem_append_right newer List.mem_cons_self)).ready

end State
end LIS.Full

/-! Two finite runs exercising the two directions of nested interruption. -/
section
open LIS.Full
-- B (key 1) suspends. A (key 0) grows on the no branch.
-- Suspend A as well, allocate C on that branch, then correct B before A.
-- Reopening A must see its previously speculative publication.
example : ∃ s : State ℕ, s.Reachable ∧ s.fresh = 3 ∧ s.saved = [] ∧
    s.log 0 = [10,11] ∧ s.log 1 = [20] ∧ s.log 2 = [30] := by
  have h : (State.start : State ℕ).Reachable := .refl
  have a := h.tail .install
  have b := a.tail .install
  have outer := (b.tail .enter).tail .suspend
  have grow := (outer.tail .enter).tail (.publish [10])
  have inner := (grow.tail .enter).tail .suspend
  have c := ((inner.tail .install).tail .enter).tail (.publish [30])
  have back := c.tail (.restore [⟨[⟨0,[10]⟩],[]⟩])
  have both := ((back.tail .enter).tail (.publish [11])).tail (.publish [20])
  exact ⟨_,both,rfl,rfl,rfl,rfl,rfl⟩

-- A suspends while B is waiting. Both must be restorable after C grows.
example : ∃ s : State ℕ, s.Reachable ∧ s.log 0 = [1] ∧ s.log 1 = [2] ∧ s.log 2 = [3] := by
  have h : (State.start : State ℕ).Reachable := .refl
  have both := (((h.tail .install).tail .install).tail .enter).tail .enter
  have c := (((both.tail .suspend).tail .install).tail .enter).tail (.publish [3])
  have a := (c.tail (.restore [])).tail (.publish [1])
  exact ⟨_,a.tail (.publish [2]),rfl,rfl,rfl⟩
end
