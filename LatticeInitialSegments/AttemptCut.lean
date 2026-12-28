module
public import LatticeInitialSegments.RankedRounds

/-! Locate the precise attempt named by a refusal, including when
the ticket came from a recursive call many frames below the top.
The caller can keep exactly the older entries and the same switch. -/
@[expose] public section
namespace LIS.Full.Splitting.Priority
open Guess Machine Cover
set_option synthInstance.maxSize 4096

variable {C : Routes} {p : Policy} {hp : Computable₂ p} {w v : Entries}
  {b : Bool} {d : Slot} {t c i a : ℕ} {f g : Chain} {o : Node}
  {src : Query.Source} {r : Route}

def issuer (c : ℕ) := (resume (notice c).1).2.1

theorem stopped_writer (stop : Stopped hp t f g c) :
    writer (nodeOf c) (issuer c) (notice c).1.2.2.1 (sourceOf c) (oldName c) :: g <:+ f := by
  induction stop with
  | here =>
    unfold nodeOf issuer sourceOf oldName
    rw [notice_refuse,resume_save]
    exact List.suffix_refl _
  | skip _ ih => exact List.suffix_cons_iff.mpr (.inr ih)

theorem Valid.locate (h : Valid C hp w) (mem : writer o i r src a :: g <:+ chain C w) :
    ∃ v b, v ++ [(b,⟨o,g,src.1,src.2,element o a,some i⟩)] <+: w := by
  induction h with
  | empty => change _ <:+ ([] : Chain) at mem; simp at mem
  | @push w old b x d _ _ _ parent _ _ ih =>
    rw [chain_snoc] at mem
    have older (sub : writer o i r src a :: g <:+ d.older) :
        ∃ v b', v ++ [(b',⟨o,g,src.1,src.2,element o a,some i⟩)] <+: w ++ [(b,d)] := by
      rw [parent] at sub
      rcases List.suffix_cons_iff.mp sub with eq|tail
      · simp [writer,Cover.edge] at eq
      obtain ⟨v,b',pre⟩ := ih tail
      exact ⟨v,b',pre.trans (List.prefix_append _ _)⟩
    obtain ⟨u,l,e,y,k,_|j⟩ := d
    · change _ <:+ restrict u y :: l at mem
      rcases List.suffix_cons_iff.mp mem with eq|tail
      · simp [writer,restrict] at eq
      exact older tail
    change _ <:+ writer u j (C.route l) (e,y) (num k) :: l at mem
    rcases List.suffix_cons_iff.mp mem with eq|tail
    · obtain ⟨hd,rfl⟩ := List.cons.inj eq
      simp only [writer,Prod.mk.injEq,Option.some.injEq] at hd
      obtain ⟨rfl,he,_,rfl,_,hi,rfl⟩ := hd
      refine ⟨w,b,?_⟩
      rw [element_num,he,hi]
    exact older tail

/-- Replacement does not alter the underlying switch or its input. -/
theorem Valid.replace (h : Valid C hp (v ++ [(b,d)])) (new : Slot)
    (node : new.node = d.node) (index : new.index = d.index) (parent : new.older = d.older)
    (base : (Switch.space new.node).Legal new.base) (why : Justified C hp new) :
    Valid C hp (v ++ [(b,new)]) ∧ bits (v ++ [(b,new)]) = new.node := by
  generalize eq : v ++ [(b,d)] = z at h
  cases h with
  | empty => simp at eq
  | @push w old j x a legal o i f =>
    have len : v.length = w.length := by simpa using congrArg List.length eq
    obtain ⟨rfl,e⟩ := List.append_inj eq len
    obtain ⟨rfl,rfl⟩ := Prod.mk.inj (List.cons.inj e).1
    refine ⟨.push old _ x _ legal (node.trans o) (index.trans i) (parent.trans f) base why,?_⟩
    simp [node,o,bits,child]

/-- The saved attempt, read from the ticket without searching for a
matching element in a possibly different lattice. -/
noncomputable def original (c : ℕ) : Slot :=
  ⟨nodeOf c,rest c,(sourceOf c).1,(sourceOf c).2,element (nodeOf c) (oldName c),some (issuer c)⟩

noncomputable def revised (c i : ℕ) : Slot :=
  ⟨nodeOf c,rest c,(sourceOf c).1,target c,
    element (nodeOf c) ((notice c).2.2.1.getD (oldName c)),(notice c).2.2.1.map (fun _ => i)⟩

theorem decrease (stop : Stopped hp t f (rest c) c) (h : Wired C f) (i : ℕ) :
    rank (revised c i) < rank (original c) := by
  unfold rank revised original
  cases answer : (notice c).2.2.1 with
  | none => exact Nat.succ_pos _
  | some a => exact Nat.succ_lt_succ (weight_lt (stop.drop h answer).2.1)

theorem justified (stop : Stopped hp t f (rest c) c) (h : Wired C f) (i : ℕ) :
    Justified C hp (revised c i) := by
  intro fixed
  have reason := stop.cause h
  unfold revised at fixed ⊢
  cases answer : (notice c).2.2.1 with
  | some a => rw [answer] at fixed; contradiction
  | none =>
    rw [answer] at reason
    exact ⟨(sourceOf c).2,_,_,_,rfl,reason⟩

end LIS.Full.Splitting.Priority
