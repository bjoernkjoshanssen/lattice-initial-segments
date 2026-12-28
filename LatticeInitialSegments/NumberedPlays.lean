module
public import LatticeInitialSegments.StageHomogeneity
public import LatticeInitialSegments.StageMonitors

/-! Replay in a fixed data type. Only the splitting question can carry
a lattice element. Replacing it by its table index commutes with replay,
including waits, arbitrary replies, and the three-edge continuations. -/
@[expose] public section
namespace LIS.Full.Splitting
open Guess Dialogue
attribute [local instance] coding

variable {o : Node} {A B : Type}

noncomputable def numbered (c : Command (Stage o) A) : Command ℕ A :=
  c.map fun a => (a.1,a.2.1,a.2.2.1.map num,a.2.2.2)

@[simp] theorem numbered_done (x : A) : numbered (o := o) (done x) = done x := rfl
@[simp] theorem numbered_none : numbered (o := o) (A := A) none = none := rfl
@[simp] theorem numbered_split (s : Word) (l : Stage o) :
    numbered (A := A) (split s l) = split s (num l) := rfl
@[simp] theorem numbered_conv (s : Word) (h z : ℕ) :
    numbered (o := o) (A := A) (converge s h z) = converge s h z := rfl

theorem numbered_ask [Primcodable B] [Inhabited B] (c : Command (Stage o) A)
    (g : B → Play (Stage o) A) (h : List ℕ) :
    numbered (ask c g h) = ask (numbered c) (fun b t => numbered (g b t)) h := by
  unfold ask
  split <;> rfl

theorem numbered_middle (d z : ℕ) (v : Vertices) (g : Interior → Play (Stage o) A)
    (h : List ℕ) : numbered (middle d z v g h) =
      middle d z v (fun b t => numbered (g b t)) h := by
  simp only [middle,numbered_ask,numbered_conv]

theorem numbered_relay (c : Command (Stage o) A) (g : A → Command (Stage o) B) :
    numbered (relay c g) = relay (numbered c) (fun x => numbered (g x)) := by
  rcases c with _|⟨_|a,q⟩ <;> rfl

/-- The very same compiled question is sent to the common monitor. -/
theorem ask_numbered (r : Route) (codes : Codes) (src : Query.Source)
    (c : Command (Stage o) A) :
    Machine.ask r codes src (numbered c) = Machine.ask r codes src c := by
  rcases c with _|⟨_|a,s,_|k,h,z⟩ <;> rfl

namespace Selectors
variable (S : Selectors)

def raw (o : Node) : Choices ℕ := ⟨S.label o,S.meet o,S.hom o⟩

/-- In particular, the meet is taken in the saved lattice. -/
noncomputable def play (o : Node) (x : Job ℕ) : Play ℕ Patch :=
  let m := S.label o x.2.2.2
  ask (split x.2.1.1 (infimum o x.1 m)) ((S.raw o).interpolate m x)

theorem transport_eq (w : Stems) (e : Link) (h : List ℕ) :
    numbered ((S.choices o).transport w e h) = (S.raw o).transport w e h := by
  simp only [Choices.transport,numbered_middle,numbered_done,choices,raw]

theorem resume_eq (w : Stems) (q : Query.Pair) (b : Vertices) (v : Interior) (h : List ℕ) :
    numbered ((S.choices o).resume w q b v h) = (S.raw o).resume w q b v h := by
  unfold Choices.resume
  split
  · exact S.transport_eq _ _ _
  · rfl

theorem interpolate_eq (l k : Stage o) (w : Stems) (q : Query.Pair) (h : List ℕ) :
    numbered ((S.choices o).interpolate l (k,w) q h) =
      (S.raw o).interpolate (num l) (num k,w) q h := by
  simp only [Choices.interpolate,numbered_middle,S.resume_eq]
  rfl

theorem play_eq (k : Stage o) (w : Stems) (h : List ℕ) :
    S.play o (num k,w) h = numbered ((S.choices o).run (k,w) h) := by
  simp only [play,Choices.run,numbered_ask,numbered_split,S.interpolate_eq,S.num_label]
  rw [infimum_eq,element_num]
  rfl

theorem loop_eq (k : Stage o) (us : List Task) (r : Rows) (h : List ℕ) :
    loop (S.play o) (num k) us r h = numbered (loop (S.choices o).run k us r h) := by
  induction us generalizing r h with
  | nil => rfl
  | cons u us ih =>
    simp only [loop_cons,chain,numbered_relay,job,S.play_eq,ih]

end Selectors
end LIS.Full.Splitting
