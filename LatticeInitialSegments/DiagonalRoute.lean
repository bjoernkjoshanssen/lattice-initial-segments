module
public import LatticeInitialSegments.DiagonalCertificate

/-! A question about the source at an earlier switch reads only the
intervening frames. Replace the base program by the identity on the
saved product. Keep the identifiers of all intervening writers. -/
@[expose] public section
namespace LIS.Full.Splitting.Priority.Diag
open Guess Machine Cover Encodable
set_option synthInstance.maxSize 4096

variable {C : Routes} {p : Policy} {hp : Computable₂ p} {pub : Publication}
  {o v z : Node} {s t : ℕ} {g f : Chain} {x y : Word} {r a b : Route}

def piece (C : Routes) (v : Node) (f : Chain) : Route :=
  (C.pad (v,[]),(C.route f).2)

theorem piece_pr (C : Routes) : Primrec₂ (piece C) :=
  (C.pad_pr.comp (Primrec.fst.pair (.const []))).pair (.comp .snd (C.route_pr.comp .snd))

def Links (pub : Publication) (v o : Node) (r a b : Route) :=
  ∃ h : v <+: o, (pub.parent b).Laws (Switch.space o) (Switch.space v) (Stage.transition h) ∧
    ∀ ⦃x y⦄, (Switch.space o).Legal x → (pub.parent a).Maps x y →
      ∃ w, (pub.parent b).Maps x w ∧ (pub.parent r).Maps w y

private theorem map_eq {φ ψ : Map (Stage v) (Stage o)} (eq : ∀ k, φ.toFun k = ψ.toFun k) :
    φ = ψ := by
  cases φ
  cases ψ
  cases funext eq
  rfl

theorem Links.start (C : Routes) (v : Node) (g : Chain) (pub : Publication) :
    Links pub v v (C.route g) (C.route g) (piece C v []) := by
  have pad := C.pad_ok v [] ((Switch.space _).zero_mem 0)
  refine ⟨List.prefix_refl _,?_,fun x y hx m => ⟨x,Fixed.maps pad hx,m⟩⟩
  rw [show Stage.transition (List.prefix_refl v) = Map.ident (Stage v) from
    map_eq (Condition.move_self (List.prefix_refl v))]
  exact Fixed.laws pad

theorem Links.step (link : Links pub v o r a b) {i : Full.Frame} (sub : o <+: z)
    {φ : Map (Stage o) (Stage z)}
    (law : (pub.frame i).Laws (Switch.space z) (Switch.space o) φ)
    (eq : ∀ k, φ.toFun k = Stage.move sub k) :
    Links pub v z r (push a i) (push b i) := by
  obtain ⟨old,laws,via⟩ := link
  refine ⟨old.trans sub,?_,fun x y hx seen => ?_⟩
  · have same : φ.comp (Stage.transition old) = Stage.transition (old.trans sub) :=
      map_eq (fun k => (eq _).trans (Stage.move_trans old sub k))
    rw [← same]
    exact laws.comp law
  · obtain ⟨u,m,n⟩ := (RowLog.maps_comp law hx).mp seen
    obtain ⟨w,mw,out⟩ := via (m.legal law hx) n
    exact ⟨w,(RowLog.maps_comp law hx).mpr ⟨u,m,mw⟩,out⟩

theorem Links.same (link : Links pub v o r a b) {i : Full.Frame}
    (law : (pub.frame i).Laws (Switch.space o) (Switch.space o) (Map.ident _)) :
    Links pub v o r (push a i) (push b i) :=
  link.step (List.prefix_refl _) law (fun k => (Condition.move_self _ k).symm)

private def source (f : Chain) :=
  let a := f.getD 0 default
  bif a.2.2.1.isSome then child (a.1,a.2.2.1.getD false) else a.1

private theorem at_source (h : Ready hp t f o x) : source f = o := by cases h <;> rfl

theorem links (C : Routes) (ready : Ready hp t f o x) (base : Ready hp t g v y)
    {l : Chain} (eq : l ++ g = f) :
    Links (publication hp) v o (C.route g) (C.route f) (piece C v l) := by
  induction ready generalizing l with
  | root =>
    obtain ⟨rfl,rfl⟩ := List.append_eq_nil_iff.mp eq
    have same : v = [] := (at_source base).symm
    subst v
    exact Links.start _ _ _ _
  | @switch z a u f legal hx prev ih =>
    cases l with
    | nil =>
      rw [List.nil_append] at eq
      have e := (at_source base).symm.trans (congrArg source eq)
      subst g
      subst v
      exact Links.start _ _ _ _
    | cons d l =>
      obtain ⟨rfl,h⟩ := List.cons.inj eq
      exact (ih h).step (i := fixed (C.switch (z,a))) (List.prefix_append _ _)
        (Fixed.laws (C.switch_ok z a legal)) (fun _ => rfl)
  | @cone o a u f legal hx prev ih =>
    cases l with
    | nil =>
      rw [List.nil_append] at eq
      have e := (at_source base).symm.trans (congrArg source eq)
      subst g
      subst v
      exact Links.start _ _ _ _
    | cons d l =>
      obtain ⟨rfl,h⟩ := List.cons.inj eq
      exact (ih h).same (i := fixed (C.pad (o,a))) (Fixed.laws (C.pad_ok o a legal))
  | @grow o k i r src u f here prev ih =>
    cases l with
    | nil =>
      rw [List.nil_append] at eq
      have e := (at_source base).symm.trans (congrArg source eq)
      subst g
      subst v
      exact Links.start _ _ _ _
    | cons d l =>
      obtain ⟨rfl,h⟩ := List.cons.inj eq
      exact ((ih h).same (i := fixed (C.pad (o,src.2))) (Fixed.laws (C.pad_ok o _ here.base))).same
        (i := growing i) here.laws

end LIS.Full.Splitting.Priority.Diag
