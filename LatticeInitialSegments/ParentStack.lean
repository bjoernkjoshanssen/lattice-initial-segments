module
public import LatticeInitialSegments.FixedRows

/-! A persistent description of a parent. Frames are stored youngest
first. A growing frame refers to the *live* log at an immutable identifier.
A fixed frame carries the code computing its levels. The description
stays usable after retirement and across restoration of older checkpoints. -/
@[expose] public section
namespace LIS.Full

abbrev Memory := List (List Rows)
abbrev Frame := ℕ × Option Program
abbrev Route := Program × List Frame

def growing (i : ℕ) : Frame := (i,none)
def fixed (c : Program) : Frame := (0,some c)
def push (r : Route) (f : Frame) : Route := (r.1,f :: r.2)

def layer (m : Memory) (t : ℕ) (f : Frame) : List Rows :=
  Option.casesOn f.2 (m.getD f.1 []) (fun c => Fixed.rows c t)

def view (m : Memory) (t : ℕ) (r : Route) : List Rows :=
  r.2.foldr (fun f older => composeRows older (layer m t f)) (Fixed.rows r.1 t)

theorem layer_pr : Primrec (fun z : Memory × ℕ × Frame => layer z.1 z.2.1 z.2.2) :=
  Primrec.option_casesOn (g := fun z : Memory × ℕ × Frame => fun c => Fixed.rows c z.2.1)
    (.comp .snd (.comp .snd .snd)) ((Primrec.list_getD []).comp .fst
      (.comp .fst (.comp .snd .snd)))
    (Fixed.rows_pr.comp .snd (.comp .fst (.comp .snd .fst)))

theorem view_pr : Primrec (fun z : Memory × ℕ × Route => view z.1 z.2.1 z.2.2) := by
  let X := Memory × ℕ × Route
  have f : Primrec (fun z : X => z.2.2.2) := .comp .snd (.comp .snd .snd)
  have a := Fixed.rows_pr.comp (Primrec.fst.comp (Primrec.snd.comp (Primrec.snd (α := Memory)
    (β := ℕ × Route)))) (.comp .fst .snd)
  have h : Primrec (fun z : X × Frame × List Rows => (z.1.1,z.1.2.1,z.2.1)) :=
    (Primrec.fst.comp .fst).pair ((Primrec.fst.comp (.comp .snd .fst)).pair (.comp .fst .snd))
  exact Primrec.list_foldr (h := fun z : X => fun p : Frame × List Rows =>
    composeRows p.2 (layer z.1 z.2.1 p.1)) f a
    (composeRows_pr.comp (.comp .snd .snd) (layer_pr.comp h))

theorem Step.fresh_bound {α : Type} {s t : State α} (h : Step s t) :
    t.fresh ≤ s.fresh + 1 := by
  cases h <;> first | exact Nat.le_refl _ | exact Nat.le_succ _

namespace Publication
variable (p : Publication)

theorem reachable (t : ℕ) : (p.state t).Reachable := by
  unfold State.Reachable
  rw [← p.start]
  exact p.steps (Nat.zero_le _)

theorem issued_bound (t : ℕ) : (p.state t).fresh ≤ t := by
  induction t with
  | zero => rw [p.start]; exact Nat.le_refl _
  | succ t ih => exact (p.step t).fresh_bound.trans (Nat.succ_le_succ ih)

/-- A finite array suffices even if a description asks for an identifier
that has not yet been issued. -/
def memory (t : ℕ) : Memory := (List.range t).map fun i => p.rows i t

theorem memory_comp : Computable p.memory := by
  have l : Uniform (@id ℕ) (fun _ => List.range) := .fixed Primrec.list_range.to_comp
  exact (l.mapWith (f := fun _ t i => p.rows i t) (.fixed p.effective)).compute 0

theorem memory_get (t i : ℕ) : (p.memory t).getD i [] = p.rows i t := by
  by_cases h : i < t
  · simp [memory,List.getD,h]
  · have eq := (p.reachable t).safe.unused i ((p.issued_bound t).trans (le_of_not_gt h))
    simp [memory,List.getD,h,rows,eq]

def frame (f : Frame) : RowLog :=
  Option.casesOn f.2 (p.stream f.1) Fixed.stream

def parent (r : Route) : RowLog :=
  r.2.foldr (fun f older => older.comp (p.frame f)) (Fixed.stream r.1)

theorem parent_push (r : Route) (f : Frame) :
    p.parent (push r f) = (p.parent r).comp (p.frame f) := rfl

theorem frame_eq (t : ℕ) (f : Frame) : (p.frame f).rows t = layer (p.memory t) t f := by
  rcases f with ⟨i,_|c⟩
  · exact (p.memory_get t i).symm
  · rfl

theorem parent_eq (t : ℕ) (r : Route) : (p.parent r).rows t = view (p.memory t) t r := by
  obtain ⟨base,fs⟩ := r
  induction fs with
  | nil => rfl
  | cons f fs ih =>
    change composeRows ((p.parent (base,fs)).rows t) ((p.frame f).rows t) = _
    rw [ih,p.frame_eq]
    rfl

/-- The route itself is input. No bound on stack height, list of active
identifiers, or decision procedure for well-formed descriptions is needed. -/
theorem parent_comp : Computable₂ (fun r t => (p.parent r).rows t) := by
  have c := view_pr.to_comp.comp ((p.memory_comp.comp (Computable.snd (α := Route))).pair
    (Computable.snd.pair Computable.fst))
  exact c.of_eq fun z => (p.parent_eq z.2 z.1).symm

end Publication
end LIS.Full
