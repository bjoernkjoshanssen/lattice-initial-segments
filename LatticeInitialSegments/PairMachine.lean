module
public import LatticeInitialSegments.FindHom

/-! A single controller for a prescribed pair. The inputs are the current
label, two trial images, a coordinate, and the two source letters there.
All continuations are functions of these data and of the positive replies. -/
@[expose] public section
namespace LIS.Full.Dialogue

abbrev Stems := (Word × Word) × Letters
abbrev Job (L : Type) := L × Stems
/-- Common input and the two suffixes with their distinct values. -/
abbrev Link := ℕ × (Word × ℕ) × Word × ℕ
/-- A finite table and a common suffix. An empty table gives a constant. -/
abbrev Patch := ArrayMap × Word

def applyPatch (b : Patch) (a : ℕ) := entry b.1 a ++ b.2

theorem patch_pr : Primrec₂ applyPatch :=
  Primrec.list_append.comp ((Primrec.list_getD []).comp (.comp .fst .fst) .snd) (.comp .snd .fst)

structure Choices (L : Type) where
  label : ℕ × ℕ → L
  meet : MeetData L → Vertices
  hom : HomData → Maps

namespace Choices
variable {L : Type} (F : Choices L)

/-- Pick the first differing edge of the homogeneity chain. -/
def select (e : Link) (f : Maps) (v : Interior) : Patch :=
  if e.2.1.2 ≠ v.2.1 then (f.1,v.1)
  else if v.2.2.1 ≠ v.2.1 then (f.2.1,v.1)
  else if v.2.2.1 ≠ v.2.2.2 then (f.2.2,v.1)
  else ([],e.2.2.1 ++ v.1)

def homInput (w : Stems) (e : Link) : HomData :=
  (w.1.1,w.2,e.2.1.1,e.2.2.1)

def vertices (w : Stems) (e : Link) (f : Maps) : Vertices :=
  (w.1.2 ++ entry f.1 w.2.2.2, w.1.1 ++ entry f.2.1 w.2.2.1, w.1.2 ++ e.2.2.1)

def transport (w : Stems) (e : Link) : Play L Patch :=
  let f := F.hom (homInput w e)
  middle 0 e.1 (vertices w e f) fun v _ => done (select e f v)

/-- The meet chain has two k-edges. A discrepancy on either is the
finite reason to wait. Otherwise one of the two m-edges works. -/
def consistent (q : Query.Pair) (v : Interior) : Prop :=
  q.2.1.2.1 = v.2.1 ∧ v.2.2.1 = v.2.2.2

instance (q : Query.Pair) (v : Interior) : Decidable (consistent q v) := by
  unfold consistent
  infer_instance

def link (q : Query.Pair) (b : Vertices) (v : Interior) : Link :=
  if q.2.1.2.1 ≠ v.2.2.1 then (q.1,(b.1 ++ v.1,q.2.1.2.1),b.2.1 ++ v.1,v.2.2.1)
  else (q.1,(b.2.2 ++ v.1,q.2.1.2.1),q.2.2.1 ++ v.1,q.2.2.2.1)

def resume (w : Stems) (q : Query.Pair) (b : Vertices) (v : Interior) : Play L Patch :=
  if consistent q v then F.transport w (link q b v) else fun _ => none

def meetInput (m : L) (x : Job L) (q : Query.Pair) : MeetData L :=
  ((x.1,m),x.2.1.1,q.2.1.1,q.2.2.1)

def interpolate (m : L) (x : Job L) (q : Query.Pair) : Play L Patch :=
  let b := F.meet (meetInput m x q)
  let s := x.2.1.1
  middle 1 q.1 (s ++ b.1,s ++ b.2.1,s ++ b.2.2) (F.resume x.2 q b)

/-- Start or replay the request using the saved list of positive replies. -/
def run [Lattice L] (x : Job L) : Play L Patch :=
  let m := F.label x.2.2.2
  ask (split x.2.1.1 (x.1 ⊓ m)) (F.interpolate m x)

structure Effective [Primcodable L] : Prop where
  label : Computable F.label
  meet : Computable F.meet
  hom : Computable F.hom

variable [Lattice L] [BoundedOrder L] [Finite L] [Nontrivial L]
  {d : ℕ} (P : Code.Presentation L d)

structure Correct : Prop where
  label : ∀ a b k, P.unionTable.rel k a b ↔ k ≤ F.label (a,b)
  meet : ∀ x, MeetReady P x → Meets P x (F.meet x)
  hom : ∀ x, HomReady P x → Joins P x (F.hom x)

theorem exists_effective [Primcodable L] [Inhabited L] :
    ∃ F : Choices L, F.Effective ∧ F.Correct P := by
  obtain ⟨m,cm,hm⟩ := choose_label P
  obtain ⟨a,ca,ha⟩ := choose_meet P
  obtain ⟨b,cb,hb⟩ := choose_hom P
  exact ⟨⟨m,a,b⟩,⟨cm,ca,cb⟩,⟨hm,ha,hb⟩⟩

end Choices
end LIS.Full.Dialogue
