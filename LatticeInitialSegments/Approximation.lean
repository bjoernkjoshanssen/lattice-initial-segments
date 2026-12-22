module
public import LatticeInitialSegments.Oracle

/-! Finite-prefix simulation of Mathlib's relative recursion schemes. -/
@[expose] public section
namespace LIS

/-- Each finite answer is sound. Every genuine answer occurs on every
sufficiently long prefix, including the negative tests preceding a minimum. -/
structure Approx {α : Type} (p : Part α) (q : ℕ → Part α) : Prop where
  sound : ∀ {n a}, a ∈ q n → a ∈ p
  complete : ∀ {a}, a ∈ p → ∃ k, ∀ n ≥ k, a ∈ q n

namespace Approx
variable {α β : Type} {p : Part α} {q : ℕ → Part α}

theorem const (p : Part α) : Approx p (fun _ => p) :=
  ⟨fun h => h,fun h => ⟨0,fun _ _ => h⟩⟩

theorem bind {f : α → Part β} {g : ℕ → α → Part β} (h : Approx p q)
    (t : ∀ a, Approx (f a) (fun n => g n a)) :
    Approx (p.bind f) (fun n => (q n).bind (g n)) := by
  constructor
  · intro n b hb
    obtain ⟨a,e,d⟩ := Part.mem_bind_iff.mp hb
    exact Part.mem_bind_iff.mpr ⟨a,h.sound e,(t a).sound d⟩
  · intro b hb
    obtain ⟨a,e,d⟩ := Part.mem_bind_iff.mp hb
    obtain ⟨i,u⟩ := h.complete e
    obtain ⟨j,v⟩ := (t a).complete d
    exact ⟨max i j,fun n l => Part.mem_bind_iff.mpr
      ⟨a,u n (le_trans (le_max_left _ _) l),v n (le_trans (le_max_right _ _) l)⟩⟩

theorem map (h : Approx p q) (f : α → β) :
    Approx (Part.map f p) (fun n => Part.map f (q n)) := by
  constructor
  · intro n b hb
    obtain ⟨a,e,rfl⟩ := (Part.mem_map_iff _).mp hb
    exact (Part.mem_map_iff _).mpr ⟨a,h.sound e,rfl⟩
  · intro b hb
    obtain ⟨a,e,rfl⟩ := (Part.mem_map_iff _).mp hb
    obtain ⟨k,u⟩ := h.complete e
    exact ⟨k,fun n l => (Part.mem_map_iff _).mpr ⟨a,u n l,rfl⟩⟩

theorem pair {u : Part ℕ} {v : ℕ → Part ℕ} {a : Part ℕ} {b : ℕ → Part ℕ}
    (h : Approx u v) (t : Approx a b) :
    Approx (Nat.pair <$> u <*> a) (fun n => Nat.pair <$> v n <*> b n) := by
  simp only [seq_eq_bind_map,Part.bind_eq_bind,Part.map_eq_map]
  exact (h.map Nat.pair).bind (fun f => t.map f)

theorem rfind {f : ℕ → Part Bool} {g : ℕ → ℕ → Part Bool}
    (h : ∀ i, Approx (f i) (fun n => g n i)) :
    Approx (Nat.rfind f) (fun n => Nat.rfind (g n)) := by
  constructor
  · intro n a e
    exact Nat.mem_rfind.mpr ⟨(h a).sound (Nat.rfind_spec e),
      fun lt => (h _).sound (Nat.rfind_min e lt)⟩
  · intro a e
    have prev (j : ℕ) (l : j ≤ a) : ∃ k, ∀ n ≥ k, ∀ i < j, false ∈ g n i := by
      induction j with
      | zero => exact ⟨0,by simp⟩
      | succ j ih =>
        obtain ⟨k,t⟩ := ih (by omega)
        obtain ⟨m,s⟩ := (h j).complete (Nat.rfind_min e l)
        refine ⟨max k m,fun n b i hi => ?_⟩
        rcases Nat.eq_or_lt_of_le (Nat.le_of_lt_succ hi) with rfl|lt
        · exact s n (by omega)
        · exact t n (by omega) i lt
    obtain ⟨k,t⟩ := prev a le_rfl
    obtain ⟨m,s⟩ := (h a).complete (Nat.rfind_spec e)
    exact ⟨max k m,fun n b => Nat.mem_rfind.mpr
      ⟨s n (by omega),fun lt => t n (by omega) _ lt⟩⟩

end Approx
end LIS
