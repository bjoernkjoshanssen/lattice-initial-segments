module
public import LatticeInitialSegments.RoomProposal

/-! The physical word of a covered input can be evaluated immediately.
Every growing lookup is in range, and each fixed switch is total.
Later publications cannot change this value. -/
@[expose] public section
namespace LIS.Full.Splitting.Cover
open Guess Dialogue Machine
set_option synthInstance.maxSize 4096

noncomputable def liftWord (m : Memory) (x : Word) (a : Frame) : Word :=
  bif a.2.2.2.isSome then a.2.1 ++ read (logs m (a.2.2.2.getD default).1) x
  else bif a.2.2.1.isSome then Switch.image ((a.1,a.2.2.1.getD false),a.2.1) x
  else a.2.1 ++ x

noncomputable def physical (m : Memory) (f : Chain) (x : Word) :=
  f.foldl (liftWord m) x

theorem physical_comp : Computable (fun z : Memory × Chain × Word =>
    physical z.1 z.2.1 z.2.2) := by
  refine fold_comp (l := fun z : Memory × Chain × Word => z.2.1) (a := fun z => z.2.2)
    (b := fun z p => liftWord z.1 p.1 p.2) (.comp .fst .snd) (.comp .snd .snd) ?_
  let T := (Memory × Chain × Word) × Word × Frame
  have a : Primrec (fun z : T => z.2.2) := .comp .snd .snd
  have x : Computable (fun z : T => z.2.1) := .comp .fst .snd
  have y := (Primrec.fst.comp (.comp .snd a)).to_comp
  have v := Primrec.snd.comp (.comp .snd a)
  have u := (((Primrec.fst.comp a).pair
    (Primrec.option_getD.comp (.comp .fst v) (.const false))).to_comp).pair y
  have i := Primrec.fst.comp (Primrec.option_getD.comp (.comp .snd v) (.const default))
  have l := logs_pr.comp (Primrec.fst.comp .fst) i
  exact Computable.cond (Primrec.option_isSome.comp (.comp .snd v)).to_comp
    (Computable.list_append.comp y (read_pr.to_comp.comp l.to_comp x))
    (Computable.cond (Primrec.option_isSome.comp (.comp .fst v)).to_comp
      (Switch.image_comp.comp u x) (Computable.list_append.comp y x))

variable {p : Policy} {hp : Computable₂ p} {t u : ℕ} {f : Chain} {o : Node} {x y : Word}

noncomputable def image (p : Policy) (t : ℕ) := physical (run p t).1.1

theorem image_writer (hp : Computable₂ p) (t : ℕ) (f : Chain) (o : Node) (i : ℕ) (r : Route)
    (src : Query.Source) (k : ℕ) (x : Word) :
    image p t (writer o i r src k :: f) x =
      image p t f (src.2 ++ read ((publication hp).rows i t) x) := rfl

theorem Ready.stable (h : Ready hp t f o x) (le : t ≤ u) :
    image p u f x = image p t f x := by
  induction h with
  | root => rfl
  | switch _ _ _ ih | cone _ _ _ ih => exact ih
  | grow here _ ih =>
    rw [image_writer hp,image_writer hp,← read_prefix ((publication hp).rows_prefix _ le) _ here.len]
    exact ih

/-- Reflecting the prefix order uses finite laws only on the levels
through the longer word. No record is needed at the shorter word. -/
theorem Ready.order (h : Ready hp t f o y) (pre : x <+: y) :
    image p t f x <+: image p t f y ∧ (image p t f x = image p t f y → x = y) := by
  induction h generalizing x with
  | root => exact ⟨pre,id⟩
  | @switch z a y f base legal _ ih =>
    let law := Switch.atStem z a base
    have hx := legal_prefix legal pre
    obtain ⟨p,e⟩ := ih (x := law.node x) ((law.order hx legal).mpr pre)
    exact ⟨p,fun eq => pre.eq_of_length_le ((law.order legal hx).mp
      (by rw [e eq]; exact List.prefix_refl _)).length_le⟩
  | cone base legal _ ih =>
    obtain ⟨q,e⟩ := ih ((List.prefix_append_right_inj _).mpr pre)
    exact ⟨q,fun eq => List.append_cancel_left (e eq)⟩
  | grow here _ ih =>
    have hx := legal_prefix here.legal pre
    have b := lt_of_le_of_lt pre.length_le here.len
    have ok := here.good t le_rfl
    rw [image_writer hp,image_writer hp]
    obtain ⟨q,e⟩ := ih ((List.prefix_append_right_inj _).mpr
      ((ok.order b here.len hx here.legal).mpr pre))
    refine ⟨q,fun eq => pre.eq_of_length_le ?_⟩
    have back := (ok.order here.len b here.legal hx).mp
      (by rw [List.append_cancel_left (e eq)])
    exact back.length_le

end LIS.Full.Splitting.Cover
