module
public import LatticeInitialSegments.SplittingReturn

/-! Recursive requests for room. The downward pass saves unpublished
suffixes, then the upward pass publishes them from oldest to youngest.
The first question left unanswered clears the entire suffix list.
A still older interruption replaces the proposed exit. -/
@[expose] public section
namespace LIS.Full.Splitting.Cover
open Guess Dialogue Machine Encodable
set_option synthInstance.maxSize 4096

/-- Node and fixed stem, optional diagram edge, optional growing writer
(identifier, parent route, functional index, numerical label). -/
abbrev Frame := Node × Word × Option Bool × Option (ℕ × Route × ℕ × ℕ)
abbrev Chain := List Frame
abbrev Work := List (List Rows)
abbrev Pending := List (ℕ × List Rows)
abbrev Reply := ℕ × Option ℕ
abbrev Packet := Chain × Word × ℕ × Reply × Work
abbrev Resume := Chain × ℕ × Reply × Work
abbrev Refusal := Ticket × Word × Option ℕ × ℕ × ℕ

def edge (z : Switch.Edge) (x : Word) : Frame := (z.1,x,some z.2,none)
def restrict (o : Node) (x : Word) : Frame := (o,x,none,none)
def writer (o : Node) (i : ℕ) (r : Route) (src : Query.Source) (k : ℕ) : Frame :=
  (o,src.2,none,some (i,r,src.1,k))

def active (f : Chain) := f.filterMap fun a => a.2.2.2.map Prod.fst

@[simp] theorem active_edge (z : Switch.Edge) (x : Word) (f : Chain) :
    active (edge z x :: f) = active f := rfl

@[simp] theorem active_restrict (o : Node) (x : Word) (f : Chain) :
    active (restrict o x :: f) = active f := rfl

@[simp] theorem active_writer (o : Node) (i : ℕ) (r : Route) (src : Query.Source)
    (k : ℕ) (f : Chain) :
    active (writer o i r src k :: f) = i :: active f := rfl

def note (op : Op) (n v : ℕ) : Instruction := (op,none,encode (n,v),[],[])
def down (j : ℕ) (q : Packet) := note (0,[]) (j+1) (encode q)
def beginCall (j : ℕ) (d : Ticket) := note (3,[]) (j+2) (encode d)
def resume (d : Ticket) : Resume := unpack d.2.1

def returning (j : ℕ) (b : Reply) (w : Work) :=
  if w = [] then note (0,[]) (j+4) (encode b)
  else note (4,w.getD 0 []) (j+3) (encode (b,w.tail))

def address (f : Chain) (i : ℕ) (b : Reply) (w : Work) := encode (f,i,b,w)

/-- Consult the real log on entry. A suspended younger caller has
no authority to cache the old height of an older frame. -/
noncomputable def visit (j : ℕ) (q : Packet) (m : Memory) :=
  let a := q.1.getD 0 default
  let g := a.2.2.2.getD default
  let u := ((a.1,a.2.2.1.getD false),a.2.1)
  if q.1 = [] then returning j q.2.2.2.1 q.2.2.2.2
  else bif a.2.2.2.isSome then
    beginCall j (a.1,address q.1.tail g.1 q.2.2.2.1 q.2.2.2.2,g.2.1,(g.2.2.1,a.2.1),
      logs m g.1,q.2.1,q.2.2.1,g.2.2.2)
  else bif a.2.2.1.isSome then
    down j (q.1.tail,Switch.image u q.2.1,Switch.demand u q.2.2.1,q.2.2.2)
  else down j (q.1.tail,a.2.1 ++ q.2.1,a.2.1.length + q.2.2.1,q.2.2.2)

abbrev Output := Command ℕ (List Rows)

/-- In either branch call the older frames from the image of the
committed word. Only the requested depth depends on the tentative result.
An inconsistent promise leaves the machine waiting for correction. -/
def follow (j : ℕ) (d : Ticket) (c : Output) :=
  let x := d.2.2.2.1.2
  let a := d.2.2.2.2
  let y := x ++ read a.1 a.2.1
  let b := (resume d).2.2.1
  let h := c.getD default
  let rows := h.1.getD []
  bif c.isSome then
    bif h.1.isSome then
      down j ((resume d).1,y,x.length + demand rows (height a),b,
        rows.drop a.1.length :: (resume d).2.2.2)
    else
      down j ((resume d).1,y,x.length + h.2.1.length,(b.1,some (encode (d,h.2))),[])
  else note (0,[]) (j+5) 0

theorem note_pr (j : ℕ) : Primrec₂ (fun op v => note op j v) :=
  Primrec.fst.pair ((Primrec.const none).pair
    ((Primrec.encode.comp ((Primrec.const j).pair .snd)).pair (.const _)))

theorem down_pr (j : ℕ) : Primrec (down j) :=
  (note_pr _).comp (.const _) .encode
theorem beginCall_pr (j : ℕ) : Primrec (beginCall j) :=
  (note_pr _).comp (.const _) .encode

theorem returning_pr (j : ℕ) : Primrec₂ (returning j) := by
  have w : Primrec (fun z : Reply × Work => z.2) := .snd
  exact Primrec.ite (Primrec.eq.comp w (.const []))
    ((note_pr _).comp (.const _) (.comp .encode .fst))
    ((note_pr _).comp ((Primrec.const 4).pair ((Primrec.list_getD []).comp w (.const 0)))
      (Primrec.encode.comp (Primrec.fst.pair (Primrec.list_tail.comp w))))

set_option maxHeartbeats 450000 in
theorem visit_comp (j : ℕ) : Computable₂ (visit j) := by
  have f : Primrec (fun z : Packet × Memory => z.1.1) := .comp .fst .fst
  have a := (Primrec.list_getD default).comp f (.const 0)
  have x := Primrec.fst.comp (.comp .snd a)
  have v := Primrec.snd.comp (.comp .snd a)
  have g := Primrec.option_getD.comp (Primrec.snd.comp v) (.const default)
  have i := Primrec.fst.comp g
  have c : Primrec (fun z : Packet × Memory => z.1.2) := .comp .snd .fst
  have y := Primrec.fst.comp c
  have n := Primrec.fst.comp (.comp .snd c)
  have b := Primrec.snd.comp (.comp .snd c)
  have rest := Primrec.list_tail.comp f
  have who := Primrec.encode.comp (rest.pair (i.pair b))
  have args := (logs_pr.comp .snd i).pair (y.pair (n.pair (.comp .snd (.comp .snd (.comp .snd g)))))
  have src := (Primrec.fst.comp (.comp .snd (.comp .snd g))).pair x
  have call := (beginCall_pr j).comp ((Primrec.fst.comp a).pair (who.pair
    ((Primrec.fst.comp (.comp .snd g)).pair (src.pair args))))
  have u := (((Primrec.fst.comp a).pair
    (Primrec.option_getD.comp (.comp .fst v) (.const false))).pair x).to_comp
  have jump := (down_pr j).to_comp.comp (rest.to_comp.pair
    ((Switch.image_comp.comp u y.to_comp).pair
      ((Switch.demand_comp.comp u n.to_comp).pair b.to_comp)))
  have coneStep := (down_pr j).comp (rest.pair ((Primrec.list_append.comp x y).pair
    ((Primrec.nat_add.comp (Primrec.list_length.comp x) n).pair b)))
  refine (Computable.cond (Primrec.eq.comp f (.const [])).decide.to_comp
    ((returning_pr j).to_comp.comp (.comp .fst b.to_comp) (.comp .snd b.to_comp))
    (Computable.cond (Primrec.option_isSome.comp (.comp .snd v)).to_comp call.to_comp
      (Computable.cond (Primrec.option_isSome.comp (.comp .fst v)).to_comp jump coneStep.to_comp))).of_eq ?_
  intro z
  simp only [visit,address,Bool.cond_eq_ite,decide_eq_true_eq]

theorem follow_pr (j : ℕ) : Primrec₂ (follow j) := by
  have v : Primrec (fun z : Ticket × Output => z.1.2.2.2) :=
    .comp .snd (.comp .snd (.comp .snd .fst))
  have f := unpack_pr (A := Resume) |>.comp
    (Primrec.fst.comp (.comp .snd (Primrec.fst (α := Ticket) (β := Output))))
  have b := Primrec.fst.comp (.comp .snd (.comp .snd f))
  have x := Primrec.snd.comp (.comp .fst v)
  have a := Primrec.snd.comp v
  have l := Primrec.fst.comp a
  have len := Primrec.list_length.comp l
  have y := Primrec.list_append.comp x (read_pr.comp l (.comp .fst (.comp .snd a)))
  have H := Primrec.nat_max.comp len (.comp .fst (.comp .snd (.comp .snd a)))
  have h := Primrec.option_getD.comp (Primrec.snd (α := Ticket) (β := Output)) (.const default)
  have rows := Primrec.option_getD.comp (Primrec.fst.comp h) (.const [])
  have ok := (down_pr j).comp ((Primrec.fst.comp f).pair (y.pair
    ((Primrec.nat_add.comp (Primrec.list_length.comp x) (demand_pr.comp rows H)).pair
      (b.pair (Primrec.list_cons.comp (Primrec.list_drop.comp len rows)
        (.comp .snd (.comp .snd (.comp .snd f))))))))
  have fail := (down_pr j).comp ((Primrec.fst.comp f).pair (y.pair
    ((Primrec.nat_add.comp (Primrec.list_length.comp x)
      (Primrec.list_length.comp (.comp .fst (.comp .snd h)))).pair
        (((Primrec.fst.comp b).pair (Primrec.option_some.comp
          (Primrec.encode.comp (Primrec.fst.pair (.comp .snd h))))).pair (.const [])))))
  exact Primrec.cond (Primrec.option_isSome.comp .snd)
    (Primrec.cond (Primrec.option_isSome.comp (.comp .fst h)) ok fail) (.const _)

end LIS.Full.Splitting.Cover
