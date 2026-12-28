module
public import LatticeInitialSegments.RoomReturn

/-! Compile the same chain into the partial route read by the question
monitors. A fixed cone implements the accumulated base of a writer.
Only the live identifier is used for the growing map. -/
@[expose] public section
namespace LIS.Full.Splitting.Cover
open Guess Machine
set_option synthInstance.maxSize 4096

structure Routes where
  base : Program
  switch : Switch.Description → Program
  pad : Node × Word → Program
  base_ok : Index base (Fixed.table (Tree.ident (Switch.space [])))
  switch_pr : Primrec switch
  switch_ok : Switch.Compiles switch
  pad_pr : Primrec pad
  pad_ok : ∀ (o : Node) (x : Word), ∀ h : (Switch.space o).Legal x,
    Index (pad (o,x)) (Fixed.table (cone (table o) x h))

theorem routes : Nonempty Routes := by
  obtain ⟨base,hb⟩ := Fixed.exists_code (Tree.ident (Switch.space []))
  obtain ⟨gen,hg,cg⟩ := Switch.compiler
  obtain ⟨l,hl,cl⟩ := Switch.levels.compile
  have u : Uniform (@id Word) (fun x y : Word => x ++ y) :=
    ⟨_,Computable.list_append.partrec,fun _ _ => rfl⟩
  obtain ⟨p,hp,cp⟩ := u.compile
  obtain ⟨q,hq,cq⟩ := Fixed.compiler
  refine ⟨base,gen,_,hb,hg,cg,hq.comp ((hl.comp .fst).pair (hp.comp .snd)),?_⟩
  intro o x h
  exact cq _ _ (cone (table o) x h) _ _ (cl o) (cp x)

namespace Routes
variable (C : Routes)

def add (a : Frame) (r : Route) :=
  let lower := push r (fixed (C.pad (a.1,a.2.1)))
  bif a.2.2.2.isSome then push lower (growing (a.2.2.2.getD default).1)
  else bif a.2.2.1.isSome then Switch.install C.switch r ((a.1,a.2.2.1.getD false),a.2.1)
  else lower

def route (f : Chain) : Route := f.foldr C.add (C.base,[])

theorem route_pr : Primrec C.route := by
  let T := Chain × Frame × Route
  have a : Primrec (fun z : T => z.2.1) := .comp .fst .snd
  have r : Primrec (fun z : T => z.2.2) := .comp .snd .snd
  have x := Primrec.fst.comp (.comp .snd a)
  have v := Primrec.snd.comp (.comp .snd a)
  have pad := C.pad_pr.comp ((Primrec.fst.comp a).pair x)
  have lower := (Primrec.fst.comp r).pair
    (Primrec.list_cons.comp ((Primrec.const 0).pair (Primrec.option_some.comp pad)) (.comp .snd r))
  have i := Primrec.fst.comp (Primrec.option_getD.comp (.comp .snd v) (.const default))
  have grow := (Primrec.fst.comp lower).pair
    (Primrec.list_cons.comp (i.pair (Primrec.const (none : Option Program))) (.comp .snd lower))
  have edge := (Switch.install_pr C.switch_pr).comp r (((Primrec.fst.comp a).pair
    (Primrec.option_getD.comp (.comp .fst v) (.const false))).pair x)
  exact Primrec.list_foldr (h := fun _ z => C.add z.1 z.2) .id (.const (C.base,[]))
    (Primrec.cond (Primrec.option_isSome.comp (.comp .snd v)) grow
      (Primrec.cond (Primrec.option_isSome.comp (.comp .fst v)) edge lower))

end Routes

variable {p : Policy} {hp : Computable₂ p} {t : ℕ} {f : Chain} {o : Node} {x : Word}
  {i : ℕ} {r : Route} {src : Query.Source} {k : Stage o}

/-- Earlier snapshots, including those before allocation, are prefixes
of the log at entry. -/
theorem Local.all (h : Local hp t i r src k x) :
    ∀ s, Good (table o) ((publication hp).rows i s) := by
  intro s
  rcases le_total t s with le|le
  · exact h.good s le
  have pre := (publication hp).rows_prefix i le
  have g := h.good t le_rfl
  have b {n : ℕ} (l : n < ((publication hp).rows i s).length) := lt_of_lt_of_le l pre.length_le
  have eq {n : ℕ} {y : Word} (l : n < ((publication hp).rows i s).length)
      (hy : y ∈ (Switch.space o).level n) :=
    read_prefix pre y (by rw [(Switch.space o).length_of_mem hy]; exact l)
  constructor
  · intro _ _ l hy
    rw [eq l hy]
    exact g.legal (b l) hy
  · intro _ _ _ _ l m hy hz
    rw [eq l hy,eq m hz]
    exact g.order (b l) (b m) hy hz
  · intro _ _ _ l hy hz
    rw [eq l hy,eq l hz]
    exact g.lengths (b l) hy hz
  · intro a _ _ _ l hy hz
    rw [eq l hy,eq l hz]
    exact g.transfer a (b l) hy hz

theorem Local.laws (h : Local hp t i r src k x) :
    ((publication hp).frame (growing i)).Laws (Switch.space o) (Switch.space o) (Map.ident _) :=
  h.all

theorem Ready.laws (h : Ready hp t f o x) (C : Routes) :
    ∃ φ, ((publication hp).parent (C.route f)).Laws (Switch.space o) (Switch.space []) φ := by
  induction h with
  | root => exact ⟨_,Fixed.laws C.base_ok⟩
  | switch base _ _ ih =>
    obtain ⟨_,old⟩ := ih
    exact ⟨_,C.switch_ok.laws base old⟩
  | cone base _ _ ih =>
    obtain ⟨_,old⟩ := ih
    exact ⟨_,old.comp (Fixed.laws (C.pad_ok _ _ base))⟩
  | grow here _ ih =>
    obtain ⟨_,old⟩ := ih
    exact ⟨_,(old.comp (Fixed.laws (C.pad_ok _ _ here.base))).comp here.laws⟩

/-- The immediate physical image is eventually visible in the same
composite log that the monitors read. No real-time bound is needed. -/
theorem Ready.maps (h : Ready hp t f o x) (C : Routes) :
    ((publication hp).parent (C.route f)).Maps x (image p t f x) := by
  induction h with
  | root legal => exact Fixed.maps C.base_ok legal
  | @switch z a x f base legal _ ih =>
    exact (C.switch_ok.maps (r := C.route f) (z := z) base legal).mpr ih
  | @cone o a x f base legal _ ih =>
    exact (RowLog.maps_comp (a := (publication hp).parent (C.route f))
      (Fixed.laws (C.pad_ok _ _ base)) legal).mpr ⟨_,Fixed.maps (C.pad_ok _ _ base) legal,ih⟩
  | @grow o k i r src x f here _ ih =>
    have pad := C.pad_ok _ _ here.base
    have legal := (here.good t le_rfl).legal here.len here.legal
    let a := ((publication hp).parent (C.route f)).comp (Fixed.stream (C.pad (o,src.2)))
    refine (RowLog.maps_comp (a := a) here.laws here.legal).mpr
      ⟨read ((publication hp).rows i t) x,⟨t,here.len,rfl⟩,?_⟩
    exact (RowLog.maps_comp (Fixed.laws pad) legal).mpr ⟨_,Fixed.maps pad legal,ih⟩

theorem Position.maps (h : Position hp t f o x) (C : Routes) :
    ((publication hp).parent (C.route f)).Maps x (out p t) := by
  rw [h.aligned]
  exact h.ready.maps C

end LIS.Full.Splitting.Cover
