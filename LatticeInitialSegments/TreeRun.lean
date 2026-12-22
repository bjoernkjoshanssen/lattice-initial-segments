module
public import LatticeInitialSegments.Conditions

/-! A run of the scheduler with actual composite trees at the saved
levels. The requirement procedure is a parameter of the construction. -/
@[expose] public section
namespace LIS.Guess
open Condition

abbrev History := Stack Condition

def Saved (w : History) (v : History) (j : Bool) (F : Condition) :=
  v ++ [(j,F)] <+: w

structure Fits (w : History) (E : Condition) : Prop where
  node : E.o = bits w
  previous : ∀ v j F, Saved w v j F → F.o = bits v ∧ F.Refines E ∧
    ∀ p k G, Saved v p k G → G.Refines F

private theorem shorter {v w : History} {j : Bool} {F : Condition}
    (h : Saved w v j F) : v <+: w := (List.prefix_append _ _).trans h

private theorem split_last {v w : History} {j k : Bool} {F G : Condition}
    (h : Saved (w ++ [(k,G)]) v j F) :
    Saved w v j F ∨ (v = w ∧ j = k ∧ F = G) := by
  have le := h.length_le
  simp only [List.length_append,List.length_singleton] at le
  by_cases e : v.length = w.length
  · obtain ⟨a,b⟩ := List.append_inj (h.eq_of_length (by simp [e])) e
    exact .inr ⟨a,by simpa using (List.cons.inj b).1⟩
  · left
    rcases List.prefix_or_prefix_of_prefix h (List.prefix_append _ _) with g|g
    · exact g
    · exact (g.eq_of_length_le (by simp; omega)) ▸ List.prefix_refl _

namespace Fits
variable {w v : History} {E F G : Condition} {j : Bool}

theorem strengthen (h : Fits w E) (e : F.o = E.o) (g : E.Refines F) : Fits w F := by
  refine ⟨e.trans h.node,fun u b A p => ?_⟩
  obtain ⟨a,c,d⟩ := h.previous _ _ _ p
  exact ⟨a,c.trans g,d⟩

theorem pop (h : Fits w E) (p : Saved w v j F) : Fits v F := by
  obtain ⟨a,_,d⟩ := h.previous _ _ _ p
  refine ⟨a,fun u b A q => ?_⟩
  have r := h.previous u b A (List.IsPrefix.trans q (shorter p))
  exact ⟨r.1,d u b A q,r.2.2⟩

theorem push (h : Fits w E) (e : F.o = E.o ++ [j]) (g : E.Refines F) :
    Fits (w ++ [(j,E)]) F := by
  refine ⟨by rw [e,h.node]; simp [bits],?_⟩
  intro v k G q
  rcases split_last q with p|⟨rfl,rfl,rfl⟩
  · exact (h.previous _ _ _ p).imp_right (fun a => ⟨a.1.trans g,a.2⟩)
  · exact ⟨h.node,g,fun u b A p => (h.previous _ _ _ p).2.1⟩

end Fits

structure State where
  stack : History
  phase : Bool
  current : Condition
  fits : Fits stack current

noncomputable def initialState : State := ⟨[],false,start,⟨rfl,by
  intro v j F h
  have := h.length_le
  simp at this⟩⟩

/-- Everything saved from depth n onward factors through E. -/
def Anchor (n : ℕ) (E : Condition) (s : State) :=
  E.Refines s.current ∧ ∀ v j F, Saved s.stack v j F → n ≤ v.length → E.Refines F

abbrev Requirement := History → Condition → Condition → Prop

def Admissible (req : Requirement) :=
  ∀ w E, Fits w E → ∃ F, F.o = E.o ∧ E.Refines F ∧
    E.root.length < F.root.length ∧ req w E F

/-- At a switch the old composite is saved. Correcting the bit at that
depth retains the same composite. -/
def Record (x y : State) :=
  ∀ v E, (v = x.stack ∧ x.phase = false ∧ E = x.current ∨ ∃ j, Saved x.stack v j E) →
    v <+: y.stack → ∃ j, Saved y.stack v j E

private theorem record_injury {x y : State} {u : History} {F : Condition}
    (p : Saved x.stack u true F) (eq : y.stack = u ++ [(false,F)]) : Record x y := by
  intro v E old new
  rw [eq] at new ⊢
  have before : v <+: x.stack := by
    rcases old with ⟨rfl,_,_⟩|⟨_,h⟩
    · exact List.prefix_refl _
    · exact shorter h
  have l : v.length ≤ u.length := by
    by_contra bad
    have g := new.eq_of_length_le (by simp; omega)
    rw [g] at before
    have e := List.prefix_or_prefix_of_prefix before p
    rcases e with e|e <;> simp at e
  rcases old with ⟨rfl,_,_⟩|⟨j,h⟩
  · have a := p.length_le
    simp only [List.length_append,List.length_singleton] at a
    omega
  have a : Saved (u ++ [(true,F)]) v j E := by
    rcases List.prefix_or_prefix_of_prefix h p with b|b
    · exact b
    · rw [b.eq_of_length_le (by simp [l])]
      exact List.prefix_refl _
  rcases split_last a with b|⟨rfl,rfl,rfl⟩
  · exact ⟨j,List.IsPrefix.trans b (List.prefix_append _ _)⟩
  · exact ⟨false,List.prefix_refl _⟩

structure Step (R : Test) (req : Requirement) (s : ℕ) (x y : State) : Prop where
  transition : Transition R s x.stack x.phase y.stack y.phase
  roots : x.current.root <+: y.current.root
  execute : x.phase = true → y.phase = false →
    req x.stack x.current y.current ∧ x.current.root.length < y.current.root.length
  record : Record x y
  keep : ∀ n E, Anchor n E x → n ≤ y.stack.length →
    (∀ v j F, Saved x.stack v j F → v.length < n → Saved y.stack v j F) → Anchor n E y

private theorem push_anchor {n : ℕ} {E F G : Condition} {j : Bool} {w : History}
    (g : F.Refines G) (a : E.Refines F)
    (h : ∀ v k H, Saved w v k H → n ≤ v.length → E.Refines H)
    {y : State} (stack : y.stack = w ++ [(j,F)]) (cur : y.current = G) :
    Anchor n E y := by
  refine ⟨cur.symm ▸ a.trans g,?_⟩
  intro v k H p l
  rw [stack] at p
  rcases split_last p with q|⟨rfl,rfl,rfl⟩
  · exact h _ _ _ q l
  · exact a

theorem step_exists (test : Node → ℕ → Bool) {req : Requirement} (ok : Admissible req)
    (s : ℕ) (x : State) : ∃ y, Step (fun o n => test o n = true) req s x y := by
  have empty : Clean (fun o n => test o n = true) s ([] : History) := by
    intro v j h
    have := h.length_le
    simp at this
  rcases scan_spec test s [] x.stack empty with ⟨_,cl⟩|⟨v,F,_,p,cl,bad⟩
  · cases f : x.phase with
    | false =>
      let j := check test s x.stack
      have g := x.current.switch_refines j
      let y : State := ⟨x.stack ++ [(j,x.current)],true,x.current.switch j,
        x.fits.push (j := j) rfl g⟩
      refine ⟨y,.inr (.inl ⟨cl,f,j,x.current,check_iff _ _ _,rfl,rfl⟩),g.roots,
        by simp [f],?_,fun n E a _ _ => ?_⟩
      · rintro v E (⟨rfl,_,rfl⟩|⟨k,h⟩) _
        · exact ⟨j,List.prefix_refl _⟩
        · exact ⟨k,List.IsPrefix.trans h (List.prefix_append _ _)⟩
      exact push_anchor (j := j) g a.1 a.2 rfl rfl
    | true =>
      obtain ⟨F,e,g,l,q⟩ := ok _ _ x.fits
      exact ⟨⟨x.stack,false,F,x.fits.strengthen e g⟩,.inr (.inr ⟨cl,f,rfl,rfl⟩),
        g.roots,fun _ _ => ⟨q,l⟩,fun _ _ h _ => h.resolve_left (by simp [f]),
        fun _ _ a _ _ => ⟨a.1.trans g,a.2⟩⟩
  · have save : Saved x.stack v true F := p
    obtain ⟨G,e,g,r⟩ := repair (x.fits.previous _ _ _ save).2.1
    let y : State := ⟨v ++ [(false,F)],true,G,(x.fits.pop save).push e g⟩
    refine ⟨y,.inl ⟨v,F,F,save,cl,bad,rfl,rfl⟩,r,by simp [y],record_injury save rfl,?_⟩
    intro n E a _ same
    have le : n ≤ v.length := by
      by_contra ng
      have h : Saved (v ++ [(false,F)]) v true F := same v true F save (Nat.lt_of_not_ge ng)
      rcases split_last h with h|h
      · have := h.length_le; simp at this
      · simp at h
    exact push_anchor (j := false) g (a.2 _ _ _ save le)
      (fun u k H h => a.2 u k H (List.IsPrefix.trans h (shorter save))) rfl rfl

structure Trace (R : Test) (req : Requirement) where
  state : ℕ → State
  init : state 0 = initialState
  next : ∀ s, Step R req s (state s) (state (s+1))

noncomputable def build (test : Node → ℕ → Bool) {req : Requirement} (ok : Admissible req) :
    Trace (fun o n => test o n = true) req where
  state := Nat.rec initialState (fun s x => (step_exists test ok s x).choose)
  init := rfl
  next s := (step_exists test ok s _).choose_spec

end LIS.Guess
