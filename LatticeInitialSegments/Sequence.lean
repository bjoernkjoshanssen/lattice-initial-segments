module
public import LatticeInitialSegments.Completeness
public import LatticeInitialSegments.Search

/-! Soundness, totality on lattice inputs, and the nested sequence. -/
@[expose] public section
namespace LIS.Code

variable {L : Type} [Lattice L] [BoundedOrder L] {d t u : ℕ}

def inclusion (P : Presentation L d) (v : Valid d t) (w : Valid d u)
    (h : Prefix d t u) : (table P v).Emb (table P w) where
  fn := Fin.castLE h.1
  inj := Fin.castLE_injective _
  exact_rel k x y := h.2 (P.idx k) x y

theorem meet_sound (P : Presentation L d) (v : Valid d t) (w : Valid d u)
    (h : Prefix d t u) (m : Meet d t u) : (inclusion P v w h).MeetStep := by
  intro k l x y e
  apply m (P.idx k) (P.idx l) x y
  rw [P.meet]
  exact e

/-- Reflection at the top label gives injectivity for free. -/
def embedding {A B : Type} {T : Table L A} {U : Table L B} (f : A → B)
    (e : ∀ k x y, U.rel k (f x) (f y) ↔ T.rel k x y) : T.Emb U where
  fn := f
  exact_rel := e
  inj := fun {x y} h => (T.laws.one _ _).mp ((e ⊤ x y).mp ((U.laws.one _ _).mpr h))

def copyEmb (P : Presentation L d) (v : Valid d t) (w : Valid d u)
    {f : ℕ} (c : Copy d t u f) : (table P v).Emb (table P w) :=
  embedding (fun x => ⟨get f x,c.1 x⟩) (fun k x y => c.2 (P.idx k) x y)

theorem hom_sound (P : Presentation L d) (v : Valid d t) (w : Valid d u)
    (h : Prefix d t u) {b : ℕ} (hom : Hom d t u b) : (inclusion P v w h).HomStep := by
  intro p q x y e
  have cond : All (get d 0) fun k => R t k p q → R t k x y := by
    intro k
    obtain ⟨k,rfl⟩ := P.idx.surjective k
    exact e k
  obtain ⟨f,g,j,hf,hg,hj,e₁,e₂,e₃,e₄⟩ := hom p q x y cond
  exact ⟨copyEmb P v w hf,copyEmb P v w hg,copyEmb P v w hj,
    Fin.ext e₁,Fin.ext e₂,Fin.ext e₃,Fin.ext e₄⟩

variable [Finite L] [Nontrivial L]

theorem run_total (P : Presentation L d) (n : ℕ) :
    ∃ t ∈ run d n, Valid d t := by
  induction n with
  | zero =>
    obtain ⟨t,h⟩ := find_total (start_exists P)
    exact ⟨t,h,(find_spec h).1⟩
  | succ n ih =>
    obtain ⟨t,ht,v⟩ := ih
    obtain ⟨w,hw⟩ := find_total (step_exists P v n)
    exact ⟨size w,run_succ.mpr ⟨t,ht,w,hw,rfl⟩,(find_spec hw).1⟩

namespace Presentation
variable (P : Presentation L d)

noncomputable def seq (n : ℕ) := (run_total P n).choose

theorem seq_mem (n : ℕ) : P.seq n ∈ run d n := (run_total P n).choose_spec.1

theorem seq_computable : Computable P.seq :=
  (run_partrec.comp (Computable.const d) Computable.id).of_eq_tot P.seq_mem

theorem valid (n : ℕ) : Valid d (P.seq n) := (run_total P n).choose_spec.2

theorem step (n : ℕ) : ∃ w, Step d (P.seq n) n w ∧ size w = P.seq (n+1) := by
  obtain ⟨t,ht,w,hw,e⟩ := run_succ.mp (P.seq_mem (n+1))
  rw [Part.mem_unique (P.seq_mem n) ht]
  exact ⟨w,find_spec hw,e⟩

theorem nested (n : ℕ) : Prefix d (P.seq n) (P.seq (n+1)) := by
  obtain ⟨w,h,e⟩ := P.step n
  rw [← e]
  exact h.2.1

noncomputable def stage (n : ℕ) := table P (P.valid n)

noncomputable def inc (n : ℕ) : (P.stage n).Emb (P.stage (n+1)) :=
  inclusion P (P.valid n) (P.valid (n+1)) (P.nested n)

theorem separates_stage (n : ℕ) : (P.stage n).Separates := by
  induction n with
  | zero => exact separates P (find_spec (p := Start d) (P.seq_mem 0))
  | succ n ih => exact (P.inc n).separates ih

theorem interpolates (n : ℕ) : (P.inc n).MeetStep ∧ (P.inc n).HomStep := by
  obtain ⟨w,h,e⟩ := P.step n
  constructor
  · apply meet_sound
    rw [← e]
    exact h.2.2.1
  · apply hom_sound (b := bits w)
    rw [← e]
    exact h.2.2.2.1

theorem universal (n : ℕ) (v : Valid d n) : ∃ f, Copy d n (P.seq (n+1)) f := by
  obtain ⟨w,h,e⟩ := P.step n
  obtain ⟨f,g⟩ := h.2.2.2.2.1 v
  rw [← e]
  exact ⟨f,g⟩

end Presentation
end LIS.Code
