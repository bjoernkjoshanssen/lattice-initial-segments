module
public import LatticeInitialSegments.RoomRoutes

/-! Read a particular writer's coverage off a commitment, even when
newer switches and growing frames intervene. At the same node this also
supplies the partial factor needed by the direct-limit degree argument. -/
@[expose] public section
namespace LIS.Full.Splitting.Cover
open Guess Machine
set_option synthInstance.maxSize 4096

variable {p : Policy} {hp : Computable₂ p} {t : ℕ} {f g : Chain} {o v : Node} {x : Word}
  {i : ℕ} {r : Route} {src : Query.Source} {k : Stage o} {C : Routes}

theorem Local.factor (h : Local hp t i r src k x) (C : Routes) (g : Chain) :
    Diagram.Factors (publication hp) o o (C.route g)
      (C.route (writer o i r src (num k) :: g)) := by
  have same : Stage.transition (List.prefix_refl o) = Map.ident (Stage o) := by
    have eq : Stage.move (List.prefix_refl o) = @id (Stage o) :=
      funext (Condition.move_self _)
    unfold Stage.transition Map.ident
    congr
  have pad := Fixed.laws (C.pad_ok _ _ h.base)
  rw [← same] at pad
  exact (Diagram.Factors.frame (p := publication hp) (r := C.route g)
    (f := fixed (C.pad (o,src.2))) (List.prefix_refl o) pad).extend h.laws

noncomputable def occurrence (C : Routes) (g : Chain) (i : ℕ) (src : Query.Source) (k : Stage o) :=
  writer o i (C.route g) src (num k) :: g

def Witness (hp : Computable₂ p) (t : ℕ) (r : Route) (i : ℕ) (src : Query.Source)
    (k : Stage o) (y : Word) :=
  (∃ φ, ((publication hp).parent r).Laws (Switch.space o) (Switch.space []) φ) ∧
  ∃ a, Local hp t i r src k a ∧
    ((publication hp).parent r).Maps (src.2 ++ read ((publication hp).rows i t) a) y

theorem Ready.occurrence (h : Ready hp t f v x)
    (mem : occurrence C g i src k <:+ f) :
    o <+: v ∧ Witness hp t (C.route g) i src k (image p t f x) ∧
      (o = v → Diagram.Factors (publication hp) o v (C.route g) (C.route f)) := by
  induction h with
  | root => simp [Cover.occurrence] at mem
  | @switch z a x f base legal _ ih =>
    rcases List.suffix_cons_iff.mp mem with eq|older
    · simp [Cover.occurrence,writer,edge] at eq
    obtain ⟨pre,seen,_⟩ := ih older
    refine ⟨pre.trans (List.prefix_append _ _),seen,fun eq => ?_⟩
    have small := pre.length_le
    have big := congrArg List.length eq
    simp only [child,List.length_append,List.length_singleton] at big
    omega
  | @cone o' a x f base legal _ ih =>
    rcases List.suffix_cons_iff.mp mem with eq|older
    · simp [Cover.occurrence,writer,restrict] at eq
    obtain ⟨pre,seen,fac⟩ := ih older
    exact ⟨pre,seen,fun e => (fac e).extend (f := fixed (C.pad (o',a)))
      (Fixed.laws (C.pad_ok _ _ base))⟩
  | @grow o' l j r source y f here old ih =>
    rcases List.suffix_cons_iff.mp mem with eq|older
    · obtain ⟨head,rfl⟩ := List.cons.inj eq
      simp only [writer,Prod.mk.injEq,Option.some.injEq] at head
      obtain ⟨rfl,base,_,rfl,rfl,index,label⟩ := head
      have same : src = source := Prod.ext index base
      subst source
      have same : k = l := by simpa only [element_num] using congrArg (element o) label
      subst l
      exact ⟨List.prefix_refl _,⟨old.laws C,y,here,old.maps C⟩,fun _ => here.factor C g⟩
    obtain ⟨pre,seen,fac⟩ := ih older
    exact ⟨pre,seen,fun e => ((fac e).extend (f := fixed (C.pad (o',source.2)))
      (Fixed.laws (C.pad_ok _ _ here.base))).extend here.laws⟩

end LIS.Full.Splitting.Cover
