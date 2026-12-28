module
public import LatticeInitialSegments.DiagramCall

/-! The special case with only fixed switches has a stronger invariant.
Every legal input eventually has an image, and this image has preimages
in every earlier route. This supplies a test of the entire diagram
scheduler without assuming that a growing splitting tree is total. -/
@[expose] public section
namespace LIS.Full.Diagram
open Guess Machine
set_option synthInstance.maxSize 2048

def first (base : Program) : Job := (0,false,[],base,[])

def cut (b : Book) (i : ℕ) : Book := (b.1.take i,route b i)

def attach (gen : Switch.Description → Program) (b : Book) (j : Bool) (x : Word) : Book :=
  (b.1 ++ [(j,b.2)],Switch.install gen b.2 ((bits b.1,j),x))

/-- This invariant records the *actual* adjacent maps, including the
stem chosen on each replacement. It is specific to the fixed case. -/
inductive Chain (gen : Switch.Description → Program) : Book → Prop where
  | start {base : Program} (h : Index base (Fixed.table (Tree.ident (Switch.space [])))) :
      Chain gen (first base).2.2
  | push {b : Book} (h : Chain gen b) (j : Bool) {x : Word}
      (hx : (Switch.space (bits b.1)).Legal x) : Chain gen (attach gen b j x)

variable {gen : Switch.Description → Program} {b : Book} {i : ℕ} {x y : Word}
  {p : Publication} {phase : Bool} {a : Decision}

theorem route_last (b : Book) (h : b.1.length ≤ i) : route b i = b.2 := by
  simp [route,List.getElem?_eq_none h]

theorem bits_last (b : Book) (h : b.1.length ≤ i) : (bits b.1).take i = bits b.1 :=
  List.take_of_length_le (by simpa [bits] using h)

theorem route_attach (gen : Switch.Description → Program) (j : Bool) (x : Word)
    (le : i ≤ b.1.length) : route (attach gen b j x) i = route b i := by
  rcases le.eq_or_lt with rfl|lt
  · simp [route,attach]
  · simp [route,attach,List.getElem?_append_left lt,lt]

theorem Chain.cut (h : Chain gen b) (i : ℕ) : Chain gen (Diagram.cut b i) := by
  induction h with
  | start h => simpa [Diagram.cut,first,route] using Chain.start (gen := gen) h
  | @push b h j x hx ih =>
    by_cases hi : i ≤ b.1.length
    · unfold Diagram.cut
      rw [route_attach _ _ _ hi]
      simpa [Diagram.cut,attach,List.take_append_of_le_length hi] using ih
    · have le : (attach gen b j x).1.length ≤ i := by simp [attach]; omega
      rw [Diagram.cut,List.take_of_length_le le,route_last _ le,Prod.mk.eta]
      exact .push h j hx

theorem Chain.change (h : Chain gen b) (hx : (Switch.space ((bits b.1).take a.1)).Legal x) :
    Chain gen (Diagram.change gen phase b a x) := by
  unfold Diagram.change
  cases resumeHere phase b a with
  | true => exact h
  | false =>
    have eq : bits (Diagram.cut b a.1).1 = (bits b.1).take a.1 := by
      simp [Diagram.cut,bits,List.map_take]
    have u := (h.cut a.1).push (edge (bits b.1) a).2 (x := x) (by rw [eq]; exact hx)
    rw [attach,eq] at u
    exact u

theorem Chain.total (h : Chain gen b) (compiler : Switch.Compiles gen) (p : Publication)
    {w : Word} (hw : (Switch.space (bits b.1)).Legal w) :
    ∃ y, (p.parent b.2).Maps w y ∧ ∀ i, Located p ((bits b.1).take i) (route b i) y := by
  induction h generalizing w with
  | @start base h =>
    have seen : (p.parent (first base).2.2.2).Maps w w := Fixed.maps h hw
    refine ⟨w,seen,fun i => ?_⟩
    rw [bits_last _ (Nat.zero_le i),route_last _ (Nat.zero_le i)]
    exact ⟨⟨_,Fixed.laws h⟩,w,hw,seen⟩
  | @push b h j x hx ih =>
    let z := (bits b.1,j)
    have eq : bits (attach gen b j x).1 = child z := by simp [attach,bits,child,z]
    rw [eq] at hw
    obtain ⟨y,mapped,loc⟩ := ih ((Switch.atStem z x hx).legal hw)
    have see : (p.parent (attach gen b j x).2).Maps w y := (compiler.maps (z := z) (p := p) (r := b.2) hx hw).mpr mapped
    refine ⟨y,see,fun i => ?_⟩
    by_cases hi : i ≤ b.1.length
    · rw [route_attach _ _ _ hi]
      have small : i ≤ (bits b.1).length := by simpa [bits] using hi
      rw [eq,child,List.take_append_of_le_length small]
      exact loc i
    · have le : (attach gen b j x).1.length ≤ i := by simp [attach]; omega
      rw [bits_last _ le,route_last _ le,eq]
      have u := (loc b.1.length).1
      rw [bits_last _ le_rfl,route_last _ le_rfl] at u
      obtain ⟨_,laws⟩ := u
      exact ⟨⟨_,compiler.laws (z := z) hx laws⟩,w,hw,see⟩

/-- The new image needed for one step of growth exists. It need not
have been computed yet at the time the switch returns. -/
def CanGrow (p : Publication) (b : Book) (w : Word) : Prop :=
  ∃ y, (p.parent b.2).Maps [0] y ∧ w <+: y ∧ w.length < y.length ∧ Aligned p b y

theorem Chain.grow (h : Chain gen b) (compiler : Switch.Compiles gen)
    (here : Aligned p b y) (root : (p.parent b.2).Maps [] y) : CanGrow p b y := by
  have one : (Switch.space (bits b.1)).Legal [0] := (Switch.space _).zero_mem 1
  have zero : (Switch.space (bits b.1)).Legal [] := (Switch.space _).zero_mem 0
  obtain ⟨v,seen,loc⟩ := h.total compiler p one
  have l := (here b.1.length).1.1
  rw [bits_last _ le_rfl,route_last _ le_rfl] at l
  obtain ⟨_,laws⟩ := l
  have pre := (RowLog.Maps.order laws zero one root seen).mpr List.nil_prefix
  refine ⟨v,seen,pre,lt_of_not_ge fun bad => ?_,fun i => ⟨loc i,(here i).2⟩⟩
  have back := (RowLog.Maps.order laws one zero seen root).mp (by rw [pre.eq_of_length_le bad])
  simp at back

variable {q other : Policy} {hp : Computable₂ q} {job : Job}
  {R : Test} {t u family : ℕ}

theorem first_ready (hp : Computable₂ q) {base : Program}
    (h : Index base (Fixed.table (Tree.ident (Switch.space [])))) :
    Ready hp (first base) 0 := by
  refine ⟨?_,rfl,fun i => ?_⟩
  · change ∀ e ∈ ([] : List Event), _
    simp
  · rw [bits_last _ (Nat.zero_le i),route_last _ (Nat.zero_le i)]
    have zero : (Switch.space []).Legal [] := (Switch.space []).zero_mem 0
    refine ⟨⟨⟨_,Fixed.laws h⟩,[],zero,?_⟩,fun j _ => ?_⟩
    · exact Fixed.maps h zero
    · rw [route_last _ (Nat.zero_le j)]

theorem Finished.chain (h : Finished R gen hp other job t u family)
    (old : Chain gen job.2.2) : Chain gen (returned gen (top (history q u))).2.2 := by
  obtain ⟨a,x,eq,hx,_⟩ := h.saved
  rw [eq]
  exact old.change (a := a) hx

theorem Finished.fresh (h : Finished R gen hp other job t u family)
    (compiler : Switch.Compiles gen) (old : Chain gen job.2.2)
    (flag : (returned gen (top (history q u))).2.1 = true) :
    CanGrow (publication hp) (returned gen (top (history q u))).2.2 (out q u) := by
  apply (h.chain old).grow compiler h.ready.positions
  obtain ⟨a,x,eq,hx,seen⟩ := h.saved
  rw [eq] at flag ⊢
  have go : resumeHere job.2.1 job.2.2 a = false := by simpa [next] using flag
  simp only [next,change,go,Bool.cond_false,h.same]
  exact (compiler.root (z := edge (bits job.2.2.1) a) hx).mpr seen

end LIS.Full.Diagram
