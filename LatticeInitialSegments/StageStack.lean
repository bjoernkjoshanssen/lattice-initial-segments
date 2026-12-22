module
public import LatticeInitialSegments.StageControl

/-! Keep proof objects out of the program input. Each saved condition has
its own ordinary indices, retained when a positive guess is corrected. -/
@[expose] public section
namespace LIS.Guess.Scheduler
open Execute

structure Packed where
  E : Condition
  p : Programs
  ok : Presents p E

def Packed.book (a : Packed) : Book := (a.E.o,a.p)
def hist (w : Stack Packed) : History := w.map fun z => (z.1,z.2.E)
def books (w : Stack Packed) : Stack Book := w.map fun z => (z.1,z.2.book)

structure Config where
  w : Stack Packed
  phase : Bool
  now : Packed
  fits : Fits (hist w) now.E
  active : phase = true → 0 < w.length

abbrev Description := Stack Book × Bool × Book
def Config.code (x : Config) : Description := (books x.w,x.phase,x.now.book)
def Config.state (x : Config) : State := ⟨hist x.w,x.phase,x.now.E,x.fits⟩

theorem saved {w : Stack Packed} {n : ℕ} (h : n < w.length) :
    Saved (hist w) (hist (w.take n)) w[n].1 w[n].2.E := by
  have t := List.take_prefix (n+1) w
  rw [List.take_succ_eq_append_getElem h] at t
  simpa only [hist,Saved,List.map_append,List.map_cons,List.map_nil] using t.map (fun z => (z.1,z.2.E))

def lookup (w : Stack Book) (n : ℕ) := (w.getD n default).2
theorem lookup_pr : Primrec₂ lookup := Primrec.snd.comp (Primrec.list_getD default)
theorem lookup_eq {w : Stack Packed} {n : ℕ} (h : n < w.length) :
    lookup (books w) n = w[n].2.book := by simp [lookup,books,List.getD,h]

abbrev Input := ℕ × Description
abbrev Data := Input × ℕ × Bool

structure Frame (R : Test) where
  s : ℕ
  x : Config
  n : ℕ
  b : Bool
  good : Control.Good R (s,x.now.E.o) (n,b)

variable {R : Test}
def ix (i : Frame R) : Data := ((i.s,i.x.code),i.n,i.b)
def Result (req : Requirement) (i : Frame R) (z : Description) :=
  ∃ y : Config, y.code = z ∧ Step R req i.s i.x.state y.state

theorem clean (i : Frame R) {w : History} (p : w <+: hist i.x.w) (l : w.length ≤ i.n) :
    Clean R i.s w := by
  intro v a e
  have k := e.length_le
  simp only [List.length_append,List.length_singleton] at k
  have q : bits v ++ [true] <+: i.x.now.E.o := by
    rw [i.x.fits.node]
    simpa [bits] using (e.trans p).map Prod.fst
  have t : (bits v) <+: i.x.now.E.o := (List.prefix_append _ _).trans q
  have d := List.prefix_iff_eq_take.mp t
  rw [show (bits v).length = v.length by simp [bits]] at d
  have u := q.getElem (i := v.length) (by simp [bits])
  rw [List.getElem_append_right (by simp [bits])] at u
  have h : i.x.now.E.o.getD v.length false = true := by
    have b := q.length_le
    simp [bits] at b
    simp [List.getD,show v.length < i.x.now.E.o.length by omega,← u,bits]
  unfold Pass
  rw [d]
  exact i.good.2.1 _ (by dsimp; omega) h

abbrev Hurt (R : Test) := {i : Frame R // i.n < i.x.w.length}
def victim (i : Hurt R) := i.val.x.w[i.val.n]'i.property
def past (i : Hurt R) := i.val.x.w.take i.val.n

theorem injury (i : Hurt R) :
    Saved (hist i.val.x.w) (hist (past i)) true (victim i).2.E ∧
    Clean R i.val.s (hist (past i)) ∧ ¬ Pass R i.val.s (hist (past i)) := by
  have h := i.property
  have l : i.val.n < i.val.x.now.E.o.length := by rw [i.val.x.fits.node]; simpa [bits,hist]
  obtain ⟨a,b⟩ := i.val.good.2.2 l
  change i.val.x.now.E.o.getD i.val.n false = true at a
  rw [i.val.x.fits.node] at a
  have eq : (victim i).1 = true := by simpa [victim,bits,hist,List.getD,h] using a
  have p := saved h
  rw [show i.val.x.w[i.val.n].1 = true from eq] at p
  refine ⟨p,clean i.val (shorter p) (by simp [hist,past]),?_⟩
  change ¬ ∀ y ≤ i.val.s, R (i.val.x.now.E.o.take i.val.n) y at b
  rw [i.val.x.fits.node] at b
  simpa only [Pass,bits,hist,past,List.map_take] using b

end LIS.Guess.Scheduler
