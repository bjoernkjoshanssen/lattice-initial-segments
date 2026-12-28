module
public import LatticeInitialSegments.JumpReturn
public import LatticeInitialSegments.StageControl
public import LatticeInitialSegments.IntervalPresentation

/-! The diagram scan operates at logical rounds. Its computation uses only
ordinary questions in the common chronological history. An error in that
computation is revised there. A genuine failed positive guess is instead
repaired at the current commitment by the lattice scheduler. -/
@[expose] public section
namespace LIS.Full.Diagram
open Guess Encodable Machine
set_option synthInstance.maxSize 2048

abbrev Decision := ℕ × Bool

/-- The prefix retained by a repair, or the whole node on a fresh push. -/
def edge (o : Node) (a : Decision) :=
  (o.take a.1,if a.1 < o.length then false else a.2)

theorem edge_pr : Primrec₂ edge :=
  (Primrec.list_take.comp (.comp .fst .snd) .fst).pair
    (Primrec.ite (Primrec.nat_lt.comp (.comp .fst .snd) (.comp .list_length .fst))
      (.const false) (.comp .snd .snd))

variable {A : Type} {R : Test} {s : ℕ} {w : Stack A} {a : Decision}

/-- The data saved with a bit are arbitrary. In particular the scan has
no need to compute the total tree represented by a suspended writer. -/
theorem clean (h : Guess.Control.Good R (s,bits w) a) {v : Stack A}
    (sub : v <+: w) (le : v.length ≤ a.1) : Clean R s v := by
  intro u b pre
  have lt : u.length < v.length := by simpa [Nat.lt_iff_add_one_le] using pre.length_le
  have e : bits u ++ [true] <+: bits w := by
    simpa [bits] using (pre.trans sub).map Prod.fst
  have eq : bits u = (bits w).take u.length := by
    have q := List.prefix_iff_eq_take.mp ((List.prefix_append _ _).trans e)
    simpa [bits] using q
  have yes : (bits w).getD u.length false = true := by
    have g := e.getElem (i := u.length) (by simp [bits])
    rw [List.getElem_append_right (by simp [bits])] at g
    have m : u.length < (bits w).length := by
      simpa [bits] using lt.trans_le sub.length_le
    simp only [List.getD_eq_getElem?_getD,List.getElem?_eq_getElem m,Option.getD_some,← g]
    simp [bits]
  exact fun y hy => by rw [eq]; exact h.2.1 _ (lt.trans_le le) yes y hy

theorem select (h : Guess.Control.Good R (s,bits w) a) :
    (a.1 < w.length ∧ ∃ x, w.take a.1 ++ [(true,x)] <+: w ∧
      Clean R s (w.take a.1) ∧ ¬ Pass R s (w.take a.1) ∧
      edge (bits w) a = (bits (w.take a.1),false)) ∨
    (w.length ≤ a.1 ∧ Clean R s w ∧ (a.2 = true ↔ Pass R s w) ∧
      edge (bits w) a = (bits w,a.2)) := by
  have len : (bits w).length = w.length := by simp [bits]
  by_cases lt : a.1 < w.length
  · obtain ⟨yes,no⟩ := h.2.2 (show a.1 < (bits w).length by rwa [len])
    have eq : w[a.1].1 = true := by
      change (bits w).getD a.1 false = true at yes
      simpa [bits,List.getD,lt] using yes
    refine .inl ⟨lt,w[a.1].2,?_,clean h (List.take_prefix _ _) (List.length_take_le _ _),?_,?_⟩
    · have pre := List.take_prefix (a.1+1) w
      rw [List.take_succ_eq_append_getElem lt] at pre
      rwa [← eq,Prod.mk.eta]
    · simpa [Pass,bits,List.map_take] using no
    · simp [edge,bits,lt,List.map_take]
  · have ge := le_of_not_gt lt
    exact .inr ⟨ge,clean h (List.prefix_refl _) ge,h.1,by
      rw [edge,len,List.take_of_length_le (len.le.trans ge),ite_eq_right lt]⟩

def scan (family : ℕ) (c : Program) (caller : ℕ) (z : Guess.Control.Input) :=
  TrialJump.probe family c (caller,encode z) 0

def readDecision (e : ℕ) (x : Event) : Decision := unpack (TrialJump.output e x).2.2

theorem scan_pr (family : ℕ) (c : Program) : Primrec₂ (scan family c) :=
  (TrialJump.probe_pr family c).comp (Primrec.fst.pair (.comp .encode .snd)) (.const 0)

theorem read_pr (e : ℕ) : Primrec (readDecision e) :=
  unpack_pr.comp (.comp .snd (.comp .snd (TrialJump.output_pr e)))

/-- The caller chooses the round and supplies the current bits. The same
program works on every node, including nodes off the true path. -/
def Scans (R : Test) (e : ℕ) (c : Program) :=
  ∀ (family : ℕ) (p : Policy) (hp : Computable₂ p), TrialJump.Retries p family c →
  ∀ (z : Guess.Control.Input) (caller t : ℕ), (watch (publication hp)).Sound (history p t) →
    (run p t).1.2.1 = [] → p t (run p t) = scan family c caller z →
    ∃ u n, TrialJump.Returned hp family c (caller,encode z) t u n ∧
      Guess.Control.Good R z (readDecision e (top (history p u)))

theorem scans (test : Relative (Post.jump Post.zero) (fun z : Node × ℕ => R z.1 z.2)) :
    ∃ e c, Scans R e c := by
  obtain ⟨e,c,go⟩ := TrialJump.action (Guess.Control.control test)
  refine ⟨e,c,?_⟩
  intro family p hp handler z caller t clean free ins
  obtain ⟨u,n,b,h,eq,spec⟩ := go family p hp handler z caller t clean free ins
  exact ⟨u,n,h,by rw [readDecision,eq]; simpa only [unpack_encode]⟩

/-- From a Σ⁰₃ presentation, obtain the intended limit and ordinary machine
code for all the finite diagram scans. -/
theorem of_sigmaThree {L : Type} [SemilatticeSup L] [BoundedOrder L] [Nontrivial L]
    (S : SigmaThreePresentable (degree Post.zero) L) :
    ∃ R e c, Nonempty (Limit R ≃o L) ∧ Scans R e c := by
  rw [SigmaThreePresentable,Post.degreeJump_degree,presentation_at] at S
  obtain ⟨T⟩ := presentation_iff.mp S
  obtain ⟨_,_,test,rel,iso⟩ := proposition234 T
  obtain ⟨e,c,h⟩ := scans (R := fun o y => test o y = true) rel
  exact ⟨_,e,c,iso,h⟩

end LIS.Full.Diagram
