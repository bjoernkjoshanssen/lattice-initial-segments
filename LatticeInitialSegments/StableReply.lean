module
public import LatticeInitialSegments.QueryMonitor

/-! The bounded monitor supplies an actual reply for replay. An earlier
code can overtake the first one discovered. The least code ever accepted
wins permanently once its computation has been seen. -/
@[expose] public section
namespace LIS.Full.Query
open Encodable Nat.Partrec.Code
variable {Q W : Type} [Primcodable Q] [Primcodable W] [Inhabited W]
  {c : Program} {x : Input Q} {i j n : ℕ}

theorem scan_le (b : i < n) (h : attempt W c x i = some i)
    (a : scan W c x n = some j) : j ≤ i := by
  induction n with
  | zero => omega
  | succ n ih =>
    by_cases lt : i < n
    · obtain ⟨k,hit⟩ := scan_complete lt h
      have eq : scan W c x (n+1) = some k := by simp [scan] at hit ⊢; rw [hit]
      exact ih lt (hit.trans (eq.symm.trans a))
    · have := (scan_sound a).1
      omega

/-- Keep only the witness. The snapshot in the search code need not
be communicated to the continuation. -/
def reply (W : Type) [Primcodable W] [Inhabited W] (c : Program) (x : Input Q) :=
  (scan W c x x.2.1).map fun i => encode (unpack i : List Rows × W).2

theorem reply_pr (c : Program) : Primrec (reply (Q := Q) W c) :=
  Primrec.option_map (g := fun _ i => encode (unpack i : List Rows × W).2)
    ((scan_pr c).comp .id (.comp .fst .snd))
    (Primrec.encode.comp (Primrec.snd.comp (unpack_pr.comp .snd)))

variable {test : Q → List Rows → W → Prop} {log : ℕ → List Rows}

theorem Accepts.reply_sound (ok : Accepts c test) (hit : reply W c x = some j) :
    ∃ l w, l <+: x.1 ∧ test x.2.2 l w ∧ j = encode w := by
  obtain ⟨i,h,rfl⟩ := Option.map_eq_some_iff.mp hit
  obtain ⟨_,pre,ev⟩ := attempt_iff.mp (scan_sound h).2
  exact ⟨_,_,pre,(ok _ _ _).mp (evaln_sound ev),rfl⟩

/-- Even if publication stops, every fixed question eventually has a
fixed reply, including the precise witness on a positive answer. -/
theorem Accepts.reply_stable (ok : Accepts c test)
    (inc : ∀ ⦃s t⦄, s ≤ t → log s <+: log t) (q : Q) :
    (¬ Found test log q ∧ ∀ t, reply W c (log t,t,q) = none) ∨
    ∃ t l w, l <+: log t ∧ test q l w ∧
      ∀ s ≥ t, reply W c (log s,s,q) = some (encode w) := by
  classical
  by_cases found : Found test log q
  · right
    have ex : ∃ i t, scan W c (log t,t,q) t = some i := by
      obtain ⟨t,h⟩ := (ok.eventually inc q).mpr found
      obtain ⟨_,i,hit⟩ := refuted_iff.mp
        (show refuted W c (log t) t (q,none) = true from h)
      exact ⟨i,t,hit⟩
    obtain ⟨t,hit⟩ := Nat.find_spec ex
    obtain ⟨b,h⟩ := scan_sound hit
    obtain ⟨_,pre,ev⟩ := attempt_iff.mp h
    refine ⟨t,_,_,pre,(ok _ _ _).mp (evaln_sound ev),?_⟩
    intro s le
    have now : attempt W c (log s,s,q) (Nat.find ex) = some (Nat.find ex) :=
      attempt_iff.mpr ⟨rfl,pre.trans (inc le),evaln_mono le ev⟩
    obtain ⟨j,g⟩ := scan_complete (b.trans_le le) now
    obtain rfl := le_antisymm (scan_le (b.trans_le le) now g) (Nat.find_min' ex ⟨s,g⟩)
    simp only [reply,g,Option.map_some]
    rfl
  · refine .inl ⟨found,fun t => ?_⟩
    cases hit : reply W c (log t,t,q) with
    | none => rfl
    | some j =>
      obtain ⟨l,w,pre,h,_⟩ := ok.reply_sound hit
      exact (found ⟨t,l,w,pre,h⟩).elim

end LIS.Full.Query
