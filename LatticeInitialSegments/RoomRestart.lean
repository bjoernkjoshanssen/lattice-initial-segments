module
public import LatticeInitialSegments.RoomLaunch

/-! Read the restart data from the actual reply. The caller keeps the
older chain, including any earlier fixed switches, and can install the
new writer with its accumulated base and strictly smaller label. -/
@[expose] public section
namespace LIS.Full.Splitting.Cover
open Guess Machine
set_option synthInstance.maxSize 4096

/-- Every writer saved the route computed from the frames older than it. -/
def Wired (C : Routes) (f : Chain) :=
  ∀ o i r src a g, writer o i r src a :: g <:+ f → r = C.route g

variable {p : Policy} {hp : Computable₂ p} {M : Engine} {j t caller c a : ℕ}
  {f g : Chain} {o : Node} {C : Routes}

theorem Wired.empty (C : Routes) : Wired C [] := by
  intro _ _ _ _ _ _ mem
  simp at mem

theorem Position.initial (hp : Computable₂ p) : Position hp 0 [] [] [] := by
  refine ⟨?_,rfl,.root ((Switch.space _).zero_mem 0),rfl⟩
  change ∀ e ∈ ([] : List Event), _
  simp

theorem Wired.tail {q : Frame} (h : Wired C (q :: f)) : Wired C f :=
  fun o i r src a g mem => h o i r src a g (List.suffix_cons_iff.mpr (.inr mem))

theorem Wired.add (h : Wired C f) (o : Node) (i : ℕ) (src : Query.Source) (a : ℕ) :
    Wired C (writer o i (C.route f) src a :: f) := by
  intro v j r s b g mem
  rcases List.suffix_cons_iff.mp mem with eq|older
  · obtain ⟨e,rfl⟩ := List.cons.inj eq
    simp only [writer,Prod.mk.injEq,Option.some.injEq] at e
    exact e.2.2.2.2.1
  exact h _ _ _ _ _ _ older

theorem Wired.fixed (h : Wired C f) {q : Frame} (no : q.2.2.2 = none) :
    Wired C (q :: f) := by
  intro v j r s b g mem
  rcases List.suffix_cons_iff.mp mem with eq|older
  · rw [← (List.cons.inj eq).1] at no
    cases no
  exact h _ _ _ _ _ _ older

def nodeOf (c : ℕ) := (notice c).1.1
def sourceOf (c : ℕ) := (notice c).1.2.2.2.1
def oldName (c : ℕ) := (notice c).1.2.2.2.2.2.2.2
def newSource (c : ℕ) := shift (sourceOf c) (notice c).2.1

/-- The caller reads the smaller label directly from the reply. -/
def restartChain (C : Routes) (c i a : ℕ) :=
  writer (nodeOf c) i (C.route (rest c)) (newSource c) a :: rest c

theorem restartChain_pr (C : Routes) :
    Primrec (fun z : ℕ × ℕ × ℕ => restartChain C z.1 z.2.1 z.2.2) := by
  have c : Primrec (fun z : ℕ × ℕ × ℕ => z.1) := .fst
  have d := Primrec.fst.comp (notice_pr.comp c)
  have e := Primrec.fst.comp (.comp .fst (.comp .snd (.comp .snd (.comp .snd d))))
  have g := rest_pr.comp c
  have fields := (Primrec.fst.comp .snd).pair ((C.route_pr.comp g).pair (e.pair (.comp .snd .snd)))
  exact Primrec.list_cons.comp ((Primrec.fst.comp d).pair ((target_pr.comp c).pair
    ((Primrec.const none).pair (Primrec.option_some.comp fields)))) g

theorem Stopped.wiring (stop : Stopped hp t f g c) (h : Wired C f) :
    Wired C g ∧ (notice c).1.2.2.1 = C.route g := by
  induction stop with
  | @here o k i r src x s f =>
    rw [notice_refuse]
    exact ⟨h.tail,h o i r src (num k) f (List.suffix_refl _)⟩
  | skip _ ih => exact ih h.tail

theorem Stopped.cause (stop : Stopped hp t f g c) (h : Wired C f) :
    Cause hp (C.route g) (sourceOf c) (element (nodeOf c) (oldName c))
      (notice c).2.1 (notice c).2.2.1 (notice c).2.2.2.1 (notice c).2.2.2.2 := by
  rw [← (stop.wiring h).2]
  clear h
  induction stop with
  | here _ _ _ _ cause _ =>
    unfold sourceOf nodeOf oldName
    rw [notice_refuse]
    simp only [save,request,element_num]
    exact cause
  | skip _ ih => exact ih

theorem Stopped.drop (stop : Stopped hp t f g c) (h : Wired C f)
    (answer : (notice c).2.2.1 = some a) :
    num (element (nodeOf c) a) = a ∧
    element (nodeOf c) a < element (nodeOf c) (oldName c) ∧
    Respects (table (nodeOf c)) [] (element (nodeOf c) a)
      (observations hp (C.route g) (newSource c)) := by
  have reason := stop.cause h
  rw [answer] at reason
  generalize (notice c).2.2.2.1 = delay, (notice c).2.2.2.2 = z at reason
  cases reason with
  | drop l lt promise =>
    rw [element_num]
    exact ⟨rfl,lt,promise⟩

/-- No choice of a new label is left to the caller. The smaller
numbered label is exactly the one returned by the unanswered test. -/
theorem Stopped.restart (stop : Stopped hp t f g c) (h : Wired C f)
    (answer : (notice c).2.2.1 = some a)
    (pos : Position hp t g (nodeOf c) (target c))
    (H : Handler M j p) (B : Mounts j p)
    (first : p t (run p t) = allocate j caller (nodeOf c)) (safe : Checked p) :
    let next := restartChain C c (fresh p t) a
    element (nodeOf c) a < element (nodeOf c) (oldName c) ∧ Wired C next ∧
      Position hp (t+4) next (nodeOf c) [] ∧ out p (t+4) = out p t := by
  obtain ⟨name,lt,promise⟩ := stop.drop h answer
  obtain ⟨freshPos,same,_⟩ := pos.launch promise H B first safe
  rw [name] at freshPos
  unfold restartChain
  rw [stop.position.1]
  exact ⟨lt,(stop.wiring h).1.add _ _ _ _,freshPos,same⟩

theorem Stopped.divergence (stop : Stopped hp t f g c) (h : Wired C f)
    (answer : (notice c).2.2.1 = none)
    (pos : Position hp t g (nodeOf c) (target c)) :
    let next := restrict (nodeOf c) (target c) :: g
    Wired C next ∧ Position hp t next (nodeOf c) [] ∧
      Cause hp (C.route g) (sourceOf c) (element (nodeOf c) (oldName c))
        (notice c).2.1 none (notice c).2.2.2.1 (notice c).2.2.2.2 := by
  have reason := stop.cause h
  rw [answer] at reason
  exact ⟨(stop.wiring h).1.fixed rfl,pos.cone,reason⟩

/-- The check surrounds the entire policy, including the scheduler. -/
noncomputable def system (M : Engine) (T : TreeTest) (j : ℕ) (other : Policy) :=
  T.protect j (serve M j (mount j other))

theorem system_comp (M : Engine) (T : TreeTest) (j : ℕ) {other : Policy}
    (h : Computable₂ other) : Computable₂ (system M T j other) :=
  T.protect_comp _ (serve_comp _ _ (mount_comp _ h))

theorem system_spec (M : Engine) (T : TreeTest) (j : ℕ) (other : Policy) :
    let q := system M T j other
    Checked q ∧ Handler M j q ∧ Recovers j q ∧ Mounts j q :=
  ⟨T.checked _ _,handler_of_offers M j (recover j (mount j other)) (T.offers _ _),
    (recovers M j (mount j other)).protect T,(mounts M j other).protect T⟩

/-- All these entry points share a single computable policy. -/
theorem controller (j : ℕ) {other : Policy} (h : Computable₂ other) :
    ∃ (E : Engine) (p : Policy), Computable₂ p ∧ Checked p ∧
      Handler E j p ∧ Recovers j p ∧ Mounts j p := by
  obtain ⟨E⟩ := engine
  obtain ⟨T⟩ := treeTest
  exact ⟨E,_,system_comp E T j h,system_spec E T j other⟩

end LIS.Full.Splitting.Cover
