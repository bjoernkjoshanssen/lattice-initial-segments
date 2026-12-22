module
public import LatticeInitialSegments.TreeRun

/-! Lemma 4.2 and the consequences of finite injury for conditions. -/
@[expose] public section
namespace LIS.Guess.Trace
open Condition
variable {R : Test} {req : Requirement} (H : Trace R req)

theorem run : Run R (fun s => (H.state s).stack) (fun s => (H.state s).phase) :=
  ⟨by rw [H.init]; rfl,by rw [H.init]; rfl,fun s => (H.next s).transition⟩

def word (s : ℕ) := (H.state s).current.root

theorem lemma42 {s t : ℕ} (le : s ≤ t) : H.word s <+: H.word t := by
  induction t,le using Nat.le_induction with
  | base => exact List.prefix_refl _
  | succ t _ ih => exact ih.trans (H.next t).roots

theorem future {s n : ℕ} (g : bits (H.state s).stack = path R n) {t : ℕ} (le : s ≤ t) :
    Anchor n (H.state s).current (H.state t) := by
  have len : (H.state s).stack.length = n := by simpa [bits] using congrArg List.length g
  induction t,le using Nat.le_induction with
  | base =>
    refine ⟨refl _,fun v j F h l => ?_⟩
    have b := h.length_le
    rw [len,List.length_append,List.length_singleton] at b
    omega
  | succ t lt ih =>
    have p := H.run.permanent g (t+1) (by omega)
    refine (H.next t).keep n _ ih (len ▸ p.length_le) ?_
    intro v j F h l
    have before := H.run.permanent g t lt
    rcases List.prefix_or_prefix_of_prefix h before with q|q
    · exact q.trans p
    · have eq := q.eq_of_length_le (by simp; omega)
      rw [eq] at p; exact p

noncomputable def last (n : ℕ) := (H.run.lemma43 n).choose

theorem last_spec (n : ℕ) :
    let s := H.last n
    bits (H.state s).stack = path R (n+1) ∧ (H.state s).phase = true ∧
    (H.state (s+1)).stack = (H.state s).stack ∧ (H.state (s+1)).phase = false ∧
    req (H.state s).stack (H.state s).current (H.state (s+1)).current ∧
    (H.word s).length < (H.word (s+1)).length := by
  obtain ⟨g,p,_,e,q,_⟩ := (H.run.lemma43 n).choose_spec
  exact ⟨g,p,e,q,(H.next _).execute p q⟩

theorem last_strict : StrictMono H.last := by
  intro m n lt
  by_contra ng
  have p := H.run.permanent (H.last_spec n).1 (H.last m) (le_of_not_gt ng)
  have le := (p.map Prod.fst).length_le
  change (bits (H.state (H.last n)).stack).length ≤ (bits (H.state (H.last m)).stack).length at le
  rw [(H.last_spec n).1,(H.last_spec m).1,length_path,length_path] at le
  omega

theorem unbounded (n : ℕ) : n < (H.word (H.last n+1)).length := by
  induction n with
  | zero => exact Nat.zero_lt_of_lt (H.last_spec 0).2.2.2.2.2
  | succ n ih =>
    have b := (H.lemma42 (show H.last n+1 ≤ H.last (n+1) from H.last_strict (Nat.lt_succ_self n))).length_le
    exact lt_of_le_of_lt (Nat.le_trans ih b) (H.last_spec _).2.2.2.2.2

/-- At positive depths use the condition after the final requirement. -/
noncomputable def time : ℕ → ℕ
  | 0 => 0
  | n+1 => H.last n + 1

noncomputable def final (n : ℕ) := (H.state (H.time n)).current

theorem time_mono : Monotone H.time := by
  apply monotone_nat_of_le_succ
  rintro (_|n)
  · exact Nat.zero_le _
  · exact Nat.succ_le_succ (H.last_strict.monotone (Nat.le_succ _))

theorem final_bits (n : ℕ) : bits (H.state (H.time n)).stack = path R n := by
  cases n with
  | zero => rw [time,H.init]; rfl
  | succ n => rw [time,(H.last_spec n).2.2.1]; exact (H.last_spec n).1

theorem final_node (n : ℕ) : (H.final n).o = path R n :=
  (H.state _).fits.node.trans (H.final_bits n)

theorem coherent {m n : ℕ} (h : m ≤ n) : (H.final m).Refines (H.final n) :=
  (H.future (H.final_bits m) (H.time_mono h)).1

end LIS.Guess.Trace
