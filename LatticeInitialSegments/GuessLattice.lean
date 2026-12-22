module
public import LatticeInitialSegments.GuessModels

/-! Finite lattices at all guesses, including inconsistent guesses.
A join is represented by the models on which it has value one. -/
@[expose] public section
namespace LIS.Guess
open scoped Classical

def sig (o : Node) (x : Word) : Set Word := {m | m ∈ models o ∧ ¬ Holds x m}

def Stage (o : Node) := {s : Set Word // ∃ x, Small o x ∧ sig o x = s}

namespace Stage
variable {o v w : Node}

instance : PartialOrder (Stage o) := PartialOrder.lift (fun s => s.val) Subtype.val_injective

def ofWord (o : Node) (x : Word) (h : Small o x) : Stage o := ⟨_,x,h,rfl⟩

noncomputable def rep (s : Stage o) : Word := s.property.choose

theorem small (s : Stage o) : Small o s.rep := s.property.choose_spec.1
@[simp] theorem of_rep (s : Stage o) : ofWord o s.rep s.small = s :=
  Subtype.ext s.property.choose_spec.2

theorem le_iff {x y : Word} (hx : Small o x) (hy : Small o y) :
    ofWord o x hx ≤ ofWord o y hy ↔ Below o x y := by
  change sig o x ⊆ sig o y ↔ _
  constructor
  · intro h m hm e
    by_contra bad
    exact (h ⟨hm,bad⟩).2 e
  · exact fun h m g => ⟨g.1,fun e => g.2 (h m g.1 e)⟩

theorem inside (s : Stage o) {m : Word} (h : m ∈ s.val) : m ∈ models o := by
  rw [← of_rep s] at h
  exact h.1

instance : Finite (Stage o) := by
  let f := fun (s : Stage o) (i : Fin (models o).length) => decide ((models o).get i ∈ s.val)
  apply Finite.of_injective f
  intro s t e
  apply Subtype.ext
  apply Set.ext
  intro m
  by_cases h : m ∈ models o
  · obtain ⟨i,rfl⟩ := List.mem_iff_get.mp h
    simpa [f] using congrArg (fun b => b i = true) e
  · exact iff_of_false (fun a => h (s.inside a)) (fun a => h (t.inside a))

theorem small_append {x y : Word} (hx : Small o x) (hy : Small o y) : Small o (x ++ y) := by
  intro a ha
  exact (List.mem_append.mp ha).elim (hx a) (hy a)

noncomputable instance : SemilatticeSup (Stage o) where
  sup x y := ofWord o (x.rep ++ y.rep) (small_append x.small y.small)
  le_sup_left x y := by
    have h := (le_iff x.small (small_append x.small y.small)).mpr
      (fun _ _ g a ha => g a (List.mem_append.mpr (.inl ha)))
    rwa [of_rep] at h
  le_sup_right x y := by
    have h := (le_iff y.small (small_append x.small y.small)).mpr
      (fun _ _ g a ha => g a (List.mem_append.mpr (.inr ha)))
    rwa [of_rep] at h
  sup_le x y z hx hy := by
    have a := (le_iff x.small z.small).mp (by simpa)
    have b := (le_iff y.small z.small).mp (by simpa)
    have h := (le_iff (small_append x.small y.small) z.small).mpr
      (fun m hm g j hj => (List.mem_append.mp hj).elim (a m hm g j) (b m hm g j))
    rwa [of_rep z] at h

theorem word_join {x y : Word} (hx : Small o x) (hy : Small o y) :
    ofWord o (x ++ y) (small_append hx hy) = ofWord o x hx ⊔ ofWord o y hy := by
  apply le_antisymm
  · generalize e : ofWord o x hx ⊔ ofWord o y hy = z
    have a := (le_iff hx z.small).mp (by rw [of_rep,← e]; exact le_sup_left)
    have b := (le_iff hy z.small).mp (by rw [of_rep,← e]; exact le_sup_right)
    have h := (le_iff (small_append hx hy) z.small).mpr
      (fun m hm g j hj => (List.mem_append.mp hj).elim (a m hm g j) (b m hm g j))
    rwa [of_rep z] at h
  · exact sup_le ((le_iff _ _).mpr (fun _ _ g a ha => g a (List.mem_append.mpr (.inl ha))))
      ((le_iff _ _).mpr (fun _ _ g a ha => g a (List.mem_append.mpr (.inr ha))))

instance : BoundedOrder (Stage o) where
  bot := ofWord o [] (by simp [Small])
  top := ofWord o [1] (by simp [Small])
  bot_le s := by
    conv => rhs; rw [← of_rep s]
    exact (le_iff _ _).mpr (by simp [Below,Holds])
  le_top s := by
    conv => lhs; rw [← of_rep s]
    exact (le_iff _ _).mpr (fun _ hm h => ((constants hm).2 (h 1 List.mem_cons_self)).elim)

instance : Nontrivial (Stage o) := by
  obtain ⟨m,l,e⟩ := List.exists_cons_of_ne_nil (models_ne o)
  refine ⟨⊤,⊥,fun h => ?_⟩
  have g : Below o [1] [] := (le_iff (by simp [Small]) (by simp [Small])).mp (le_of_eq h)
  have hm : m ∈ models o := by rw [e]; exact List.mem_cons_self
  exact (constants hm).2 (g m hm (by simp [Holds]) _ List.mem_cons_self)

theorem single {a : ℕ} (h : a < o.length+2) : Small o [a] := by simpa [Small]

theorem by_letters {x : Word} (hx : Small o x) (s : Stage o) :
    ofWord o x hx ≤ s ↔ ∀ a (ha : a ∈ x), ofWord o [a] (single (hx a ha)) ≤ s := by
  conv => lhs; rhs; rw [← of_rep s]
  rw [le_iff]
  constructor
  · intro h a ha
    conv => rhs; rw [← of_rep s]
    exact (le_iff _ _).mpr (fun m hm g => by simpa [Holds] using h m hm g a ha)
  · intro h m hm g a ha
    have e := h a ha
    rw [← of_rep s,le_iff] at e
    exact e m hm g _ List.mem_cons_self

noncomputable def lower (s t : Stage o) : Word :=
  (List.range (o.length+2)).filter fun a =>
    decide (∃ h : a < o.length+2, ofWord o [a] (single h) ≤ s ∧ ofWord o [a] (single h) ≤ t)

theorem lower_small (s t : Stage o) : Small o (lower s t) :=
  fun _ h => List.mem_range.mp (List.mem_filter.mp h).1

theorem lower_iff (s t u : Stage o) :
    u ≤ ofWord o (lower s t) (lower_small s t) ↔ u ≤ s ∧ u ≤ t := by
  have g := (by_letters (lower_small s t) s).mpr (fun a ha => by
    obtain ⟨_,h,_⟩ := of_decide_eq_true (List.mem_filter.mp ha).2
    exact h)
  have f := (by_letters (lower_small s t) t).mpr (fun a ha => by
    obtain ⟨_,_,h⟩ := of_decide_eq_true (List.mem_filter.mp ha).2
    exact h)
  refine ⟨fun h => ⟨h.trans g,h.trans f⟩,?_⟩
  rintro ⟨a,b⟩
  rw [← of_rep u] at a b ⊢
  apply (le_iff _ _).mpr
  intro m _ e j hj
  exact e j (List.mem_filter.mpr ⟨List.mem_range.mpr (u.small j hj),
    decide_eq_true ⟨u.small j hj,(by_letters _ _).mp a j hj,(by_letters _ _).mp b j hj⟩⟩)

noncomputable instance : Lattice (Stage o) where
  inf s t := ofWord o _ (lower_small s t)
  inf_le_left s t := ((lower_iff s t _).mp le_rfl).1
  inf_le_right s t := ((lower_iff s t _).mp le_rfl).2
  le_inf _ _ _ a b := (lower_iff _ _ _).mpr ⟨a,b⟩

theorem grow {x : Word} (h : o <+: v) (hx : Small o x) : Small v x :=
  fun a ha => (hx a ha).trans_le (Nat.add_le_add_right h.length_le _)

theorem transport {x y : Word} (h : o <+: v) (hy : Small o y) (e : Below o x y) :
    Below v x y := by
  obtain ⟨l,rfl⟩ := h
  induction l using List.reverseRecOn with
  | nil => simpa
  | append_singleton l b ih =>
    rw [← List.append_assoc]
    exact below_next (grow (List.prefix_append _ _) hy) ih b

noncomputable def move (h : o <+: v) (s : Stage o) : Stage v :=
  ofWord v s.rep (grow h s.small)

theorem move_word (h : o <+: v) {x : Word} (hx : Small o x) :
    move h (ofWord o x hx) = ofWord v x (grow h hx) := by
  apply le_antisymm
  · exact (le_iff _ _).mpr (transport h hx ((le_iff _ _).mp (le_of_eq (of_rep _))))
  · exact (le_iff _ _).mpr (transport h (ofWord o x hx).small
      ((le_iff _ _).mp (le_of_eq (of_rep _).symm)))

theorem move_trans (h : o <+: v) (g : v <+: w) (s : Stage o) :
    move g (move h s) = move (h.trans g) s := move_word g (grow h s.small)

noncomputable def transition (h : o <+: v) : Map (Stage o) (Stage v) where
  toFun := move h
  zero := move_word h (x := []) (by simp [Small])
  one := move_word h (x := [1]) (by simp [Small])
  join x y := (move_word h (small_append x.small y.small)).trans
    (word_join (grow h x.small) (grow h y.small))

end Stage
end LIS.Guess
