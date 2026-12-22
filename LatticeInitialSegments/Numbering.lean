module
public import LatticeInitialSegments.Diagonal
public import LatticeInitialSegments.Simulation

/-! A primitive recursive numbering of finite functionals. Even a program
giving contradictory answers on different words induces a persistent functional
because the first successful stage wins. -/
@[expose] public section
namespace LIS.FiniteUse
open Encodable Denumerable Nat.Partrec.Code

abbrev Input := ℕ × ℕ × Word

def trial (z : Input) (s : ℕ) : Option ℕ :=
  if z.2.1 < s then evaln s (ofNat Program z.1) (encode (z.2.1,z.2.2.take s.unpair.1))
  else none

theorem trial_pr : Primrec₂ trial :=
  Primrec.ite (Primrec.nat_lt.comp (.comp .fst (.comp .snd .fst)) .snd)
    (primrec_evaln.comp ((Primrec.snd.pair ((Primrec.ofNat Program).comp (.comp .fst .fst))).pair
      (Primrec.encode.comp ((Primrec.fst.comp (.comp .snd .fst)).pair
        (Primrec.list_take.comp (Code.size_pr.comp .snd) (.comp .snd (.comp .snd .fst)))))))
    (.const none)

def scan (z : Input) : ℕ → Option ℕ :=
  Nat.rec none fun s old => Option.casesOn old (trial z s) some

theorem scan_pr : Primrec₂ scan :=
  Primrec.nat_rec (g := fun z p => Option.casesOn (motive := fun _ => Option ℕ) p.2 (trial z p.1) some)
    (.const none) (Primrec.option_casesOn (g := fun _ a => some a) (.comp .snd .snd)
      (trial_pr.comp .fst (.comp .fst .snd)) (Primrec.option_some.comp .snd))

variable {z : Input} {n m s a e i : ℕ} {w v : Word}

theorem keep (le : n ≤ m) (h : scan z n = some a) : scan z m = some a := by
  induction m,le using Nat.le_induction with
  | base => exact h
  | succ m _ ih => simp [scan,show Nat.rec (motive := fun _ => Option ℕ) none
      (fun s old => Option.casesOn old (trial z s) some) m = some a from ih]

theorem witness (h : scan z n = some a) : ∃ s < n, trial z s = some a := by
  induction n with
  | zero => contradiction
  | succ n ih =>
    change Option.casesOn (scan z n) (trial z n) some = some a at h
    cases g : scan z n with
    | none => exact ⟨n,by omega,by simpa [g] using h⟩
    | some b =>
      have eq : b = a := by simpa [g] using h
      subst b
      obtain ⟨s,l,t⟩ := ih g
      exact ⟨s,by omega,t⟩

theorem success (t : trial z s = some a) (l : s < n) : ∃ b, scan z n = some b := by
  suffices ∃ b, scan z (s+1) = some b by
    obtain ⟨b,h⟩ := this
    exact ⟨b,keep l h⟩
  change ∃ b, Option.casesOn (scan z s) (trial z s) some = some b
  cases scan z s <;> simp [t]

theorem same (p : w <+: v) (l : n ≤ w.length) :
    scan (e,i,w) n = scan (e,i,v) n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    have b : n.unpair.1 ≤ w.length := by
      have h := Nat.left_le_pair n.unpair.1 n.unpair.2
      rw [Nat.pair_unpair] at h
      omega
    have g : v.take n.unpair.1 = w.take n.unpair.1 := by
      conv => rhs; rw [List.prefix_iff_eq_take.mp p]
      rw [List.take_take,min_eq_left b]
    change Option.casesOn (motive := fun _ => Option ℕ) (scan (e,i,w) n) (trial (e,i,w) n) some =
      Option.casesOn (motive := fun _ => Option ℕ) (scan (e,i,v) n) (trial (e,i,v) n) some
    rw [ih (by omega)]
    simp only [trial,g]

def numbered (e : ℕ) : Functional where
  eval z := scan (e,z) z.2.length
  comp := (scan_pr.comp ((Primrec.const e).pair .id) (Primrec.list_length.comp .snd)).to_comp
  bound := by
    intro i w a h
    obtain ⟨s,l,t⟩ := witness h
    have : i < s := by by_contra b; simp [trial,b] at t
    exact this.trans l
  persists := by
    intro i w v a p h
    exact keep p.length_le ((same p le_rfl).symm.trans h)

theorem numbered_pr : Primrec (fun z : Input => (numbered z.1).eval z.2) :=
  scan_pr.comp .id (Primrec.list_length.comp (.comp .snd .snd))

end LIS.FiniteUse
