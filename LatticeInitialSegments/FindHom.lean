module
public import LatticeInitialSegments.FindMeet

/-! Search for homogeneity maps on the actual source alphabet. Each map is a
finite array of words. It is checked for preservation of every congruence,
including those unrelated to the requested pair. -/
@[expose] public section
namespace LIS.Full.Dialogue

abbrev ArrayMap := List Word
abbrev Maps := ArrayMap × ArrayMap × ArrayMap
/-- Coordinate and prescribed letters. -/
abbrev Letters := ℕ × ℕ × ℕ
abbrev HomData := Word × Letters × Word × Word

def entry (f : ArrayMap) (a : ℕ) := f.getD a []

variable {L : Type} [Lattice L] [BoundedOrder L] [Finite L] [Nontrivial L]
  {d : ℕ} (P : Code.Presentation L d)

def Preserves (s : Word) (j n : ℕ) (f : ArrayMap) :=
  (∀ a ∈ List.range (Code.size (P.seq j)),
    (entry f a).length = n ∧ Tail P s.length 0 (entry f a)) ∧
  (∀ a ∈ List.range (Code.size (P.seq j)), ∀ b ∈ List.range (Code.size (P.seq j)),
    ∀ l : L, P.unionTable.rel l a b →
      P.unionTable.project l (entry f a) = P.unionTable.project l (entry f b))

def HomReady (x : HomData) :=
  x.2.1.1 < x.1.length ∧
  x.2.1.2.1 < Code.size (P.seq x.2.1.1) ∧ x.2.1.2.2 < Code.size (P.seq x.2.1.1) ∧
  Tail P x.1.length 1 x.2.2.1 ∧ Tail P x.1.length 1 x.2.2.2 ∧
  ∀ l : L, P.unionTable.rel l x.2.1.2.1 x.2.1.2.2 →
    P.unionTable.project l x.2.2.1 = P.unionTable.project l x.2.2.2

def Joins (x : HomData) (f : Maps) :=
  Preserves P x.1 x.2.1.1 x.2.2.1.length f.1 ∧
  Preserves P x.1 x.2.1.1 x.2.2.1.length f.2.1 ∧
  Preserves P x.1 x.2.1.1 x.2.2.1.length f.2.2 ∧
  entry f.1 x.2.1.2.1 = x.2.2.1 ∧
  entry f.1 x.2.1.2.2 = entry f.2.1 x.2.1.2.2 ∧
  entry f.2.1 x.2.1.2.1 = entry f.2.2 x.2.1.2.1 ∧
  entry f.2.2 x.2.1.2.2 = x.2.2.2

variable {P} {j n : ℕ} {s : Word}

theorem Preserves.block {f : ArrayMap} (h : Preserves P s j n f) :
    P.Block j (fun i => s.length+i) n (fun a => entry f a.val) := by
  refine ⟨fun a => h.1 a.val (List.mem_range.mpr a.isLt),?_⟩
  intro k a b
  exact h.2 _ (List.mem_range.mpr a.isLt) _ (List.mem_range.mpr b.isLt) k

theorem entry_ofFn {m : ℕ} (f : Fin m → Word) (a : Fin m) :
    entry (List.ofFn f) a.val = f a := by
  simp [entry,List.getD,a.isLt]

theorem preserves_of_block {f : P.Letter j → Word}
    (h : P.Block j (fun i => s.length+i) n f) : Preserves P s j n (List.ofFn f) := by
  constructor
  · intro a ha
    let p : P.Letter j := ⟨a,List.mem_range.mp ha⟩
    rw [entry_ofFn f p]
    exact h.1 p
  · intro a ha b hb l
    let p : P.Letter j := ⟨a,List.mem_range.mp ha⟩
    let q : P.Letter j := ⟨b,List.mem_range.mp hb⟩
    rw [entry_ofFn f p,entry_ofFn f q]
    exact h.2 l p q

variable (P)

theorem joins_exists (x : HomData) (h : HomReady P x) : ∃ f, Joins P x f := by
  rcases x with ⟨s,⟨j,a,b⟩,u,v⟩
  simp only [HomReady] at h
  obtain ⟨le,ha,hb,hu,hv,same⟩ := h
  let p : P.Letter j := ⟨a,ha⟩
  let q : P.Letter j := ⟨b,hb⟩
  obtain ⟨f,g,h,hf,hg,hh,px,fq,gp,qy⟩ := P.stringHom _ p q hu hv
    (by intro i _; omega) same
  have stages : (fun i => s.length + i - 1 + 1) = (fun i => s.length + i) := by
    funext i
    omega
  rw [stages] at hf hg hh
  refine ⟨(List.ofFn f,List.ofFn g,List.ofFn h),preserves_of_block hf,
    preserves_of_block hg,preserves_of_block hh,?_⟩
  change entry (List.ofFn f) p.val = u ∧ entry (List.ofFn f) q.val = entry (List.ofFn g) q.val ∧
    entry (List.ofFn g) p.val = entry (List.ofFn h) p.val ∧ entry (List.ofFn h) q.val = v
  simp only [entry_ofFn]
  exact ⟨px,fq,gp,qy⟩

variable [Primcodable L] [Inhabited L]

omit [Primcodable L] [Inhabited L] in
theorem count_check {A : Type} [Primcodable A] {j : ℕ → A → ℕ} (h : Uniform id j) :
    Uniform id (fun i a => Code.size (P.seq (j i a))) :=
  Uniform.apply₁ (Code.size_pr.to_comp.comp P.seq_computable) h

local macro "map_check" : tactic => `(tactic|
  with_reducible repeat' first
    | exact Uniform.input
    | exact Uniform.constant _
    | apply Uniform.left
    | apply Uniform.right
    | apply Checks.conj
    | apply Checks.imp
    | apply Checks.eq
    | apply Checks.lt
    | apply Checks.each
    | apply all_labels
    | apply rel_check
    | apply tail_test
    | apply project_check
    | apply count_check
    | apply Uniform.apply₁ Primrec.list_range.to_comp
    | apply Uniform.apply₁ Computable.list_length
    | apply Uniform.apply₂ (Primrec.list_getD ([] : Word)).to_comp)

set_option maxHeartbeats 800000 in
theorem preserves_check {A : Type} [Primcodable A]
    {s : A → Word} {j n : A → ℕ} {f : A → ArrayMap}
    (hs : Uniform (@id ℕ) (fun _ => s)) (hj : Uniform (@id ℕ) (fun _ => j))
    (hn : Uniform (@id ℕ) (fun _ => n)) (hf : Uniform (@id ℕ) (fun _ => f)) :
    Checks (@id ℕ) (fun _ x => Preserves P (s x) (j x) (n x) (f x)) := by
  have test : Checks (@id ℕ) (fun _ (x : Word × ℕ × ℕ × ArrayMap) =>
      Preserves P x.1 x.2.1 x.2.2.1 x.2.2.2) := by
    unfold Preserves entry
    map_check
  exact test.comp (hs.pair (hj.pair (hn.pair hf)))

theorem choose_hom :
    ∃ f : HomData → Maps, Computable f ∧ ∀ x, HomReady P x → Joins P x (f x) := by
  apply choose_on _ _ (joins_exists P)
  · unfold HomReady
    map_check
  · unfold Joins
    have t : Uniform (@id ℕ) (fun _ => @id (HomData × Maps)) := .input
    have n := Uniform.apply₁ Computable.list_length t.left.right.right.left
    have row := fun (f : HomData × Maps → ArrayMap) => preserves_check P (f := f) (s := fun x : HomData × Maps => x.1.1)
      (j := fun x => x.1.2.1.1) (n := fun x => x.1.2.2.1.length) t.left.left
      t.left.right.left.left n
    refine (row (f := fun x => x.2.1) t.right.left).conj
      ((row (f := fun x => x.2.2.1) t.right.right.left).conj
        ((row (f := fun x => x.2.2.2) t.right.right.right).conj ?_))
    unfold entry
    map_check

end LIS.Full.Dialogue
