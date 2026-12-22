module
public import LatticeInitialSegments.Projection

/-! Recursive level trees with a bounded join map acting contravariantly
on alphabets. Only the properties of the widths needed for transfer are assumed. -/
@[expose] public section
namespace LIS

structure Space (L : Type) [Lattice L] [BoundedOrder L] where
  tab : Table L ℕ
  width : ℕ → ℕ
  positive : ∀ i, 0 < width i
  width_comp : Computable width
  project_comp : ∀ k, Computable (tab.project k)

variable {L M : Type} [Lattice L] [BoundedOrder L] [Lattice M] [BoundedOrder M]

noncomputable def Code.Presentation.space [Finite L] [Nontrivial L] {d : ℕ}
    (P : Code.Presentation L d) (c : ℕ → ℕ) (hc : Computable c) : Space L where
  tab := P.unionTable
  width i := Code.size (P.seq (c i))
  positive i := lt_of_lt_of_le (by decide : 0 < 2) (P.two_letters _)
  width_comp := Code.size_pr.to_comp.comp (P.seq_computable.comp hc)
  project_comp := P.project_comp

namespace Space

def expand (w : ℕ) (xs : List Word) : List Word :=
  xs.flatMap fun x => (List.range w).map fun a => x ++ [a]

theorem expand_pr : Primrec₂ expand :=
  Primrec.list_flatMap (g := fun z x => (List.range z.1).map fun a => x ++ [a])
    Primrec.snd (Primrec.list_map (g := fun (z : (ℕ × List Word) × Word) a => z.2 ++ [a])
      (Primrec.list_range.comp (Primrec.fst.comp Primrec.fst))
      (Primrec.list_append.comp (Primrec.snd.comp Primrec.fst)
        (Primrec.list_cons.comp Primrec.snd (.const []))))

variable (S : Space L)
def level : ℕ → List Word :=
  Nat.rec [[]] fun n xs => expand (S.width n) xs

theorem level_comp : Computable S.level :=
  Computable.nat_rec (h := fun _ z => expand (S.width z.1) z.2) Computable.id
    (.const [[]]) (expand_pr.to_comp.comp (S.width_comp.comp (.comp .fst .snd)) (.comp .snd .snd))

theorem length_of_mem {n : ℕ} {x : Word} (h : x ∈ S.level n) : x.length = n := by
  induction n generalizing x with
  | zero =>
    change x ∈ ([[]] : List Word) at h
    simp_all
  | succ n ih =>
    change x ∈ expand (S.width n) (S.level n) at h
    obtain ⟨y,hy,h⟩ := List.mem_flatMap.mp h
    obtain ⟨a,_,rfl⟩ := List.mem_map.mp h
    simp [ih hy]

def Path (X : RealSeq) := ∀ i, X i < S.width i

theorem mem_level {X : RealSeq} (h : S.Path X) (n : ℕ) : initial X n ∈ S.level n := by
  induction n with
  | zero => exact List.mem_cons_self
  | succ n ih =>
    rw [initial_succ]
    exact List.mem_flatMap.mpr ⟨_,ih,List.mem_map.mpr ⟨X n,List.mem_range.mpr (h n),rfl⟩⟩

theorem zero_mem (n : ℕ) : initial (fun _ => 0) n ∈ S.level n := S.mem_level S.positive n

theorem legal {n : ℕ} {x : Word} (h : x ∈ S.level n) (i : ℕ) (hi : i < n) :
    x.getD i 0 < S.width i := by
  induction n generalizing x with
  | zero => omega
  | succ n ih =>
    change x ∈ expand (S.width n) (S.level n) at h
    obtain ⟨y,hy,h⟩ := List.mem_flatMap.mp h
    obtain ⟨a,ha,rfl⟩ := List.mem_map.mp h
    have len := S.length_of_mem hy
    by_cases e : i < n
    · have b : i < y.length := by omega
      simpa [List.getD,List.getElem?_append_left b] using ih hy e
    · have e' : i = y.length := by omega
      rw [e']
      simpa [List.getD,len] using List.mem_range.mp ha

end Space

theorem initial_prefix (X : RealSeq) {m n : ℕ} (h : m ≤ n) :
    initial X m <+: initial X n := by
  induction n,h using Nat.le_induction with
  | base => exact List.prefix_refl _
  | succ n _ ih =>
    rw [initial_succ]
    exact ih.trans ⟨_,rfl⟩

/-- Projection equality is exactly coordinatewise agreement by Table.project_eq.
The tree is a total computable map with specifications on legal words only. -/
structure Tree (S : Space M) (D : Space L) (φ : Map L M) where
  node : Word → Word
  computable : Computable node
  legal : ∀ {n x}, x ∈ S.level n → node x ∈ D.level (node x).length
  order : ∀ {m n x y}, x ∈ S.level m → y ∈ S.level n → (node x <+: node y ↔ x <+: y)
  lengths : ∀ {n x y}, x ∈ S.level n → y ∈ S.level n → (node x).length = (node y).length
  transfer : ∀ k {n x y}, x ∈ S.level n → y ∈ S.level n →
    (D.tab.project k (node x) = D.tab.project k (node y) ↔
      S.tab.project (φ.toFun k) x = S.tab.project (φ.toFun k) y)

namespace Tree
variable {S : Space M} {D : Space L} {φ : Map L M} (T : Tree S D φ)

def height (n : ℕ) := (T.node (initial (fun _ => 0) n)).length

theorem height_comp : Computable T.height :=
  Computable.list_length.comp (T.computable.comp
    ((map_computable (Computable.const 0)).comp Primrec.list_range.to_comp))

theorem height_eq {x : Word} {n : ℕ} (h : x ∈ S.level n) :
    (T.node x).length = T.height n := T.lengths h (S.zero_mem n)

theorem growth (n : ℕ) : n ≤ T.height n := by
  induction n with
  | zero => exact Nat.zero_le _
  | succ n ih =>
    have p := S.zero_mem n
    have q := S.zero_mem (n+1)
    have e := (T.order p q).mpr (initial_prefix _ (Nat.le_succ n))
    have g := e.length_le
    have neq : T.height n ≠ T.height (n+1) := by
      intro eq
      have same := List.prefix_iff_eq_take.mp e
      unfold height at eq
      rw [eq,List.take_length] at same
      have rev := (T.order q p).mp (by rw [same])
      simpa using rev.length_le
    change T.height n ≤ T.height (n+1) at g
    omega

def image (X : RealSeq) : RealSeq := fun i => (T.node (initial X (i+1))).getD i 0

theorem image_path {X : RealSeq} (h : S.Path X) : D.Path (T.image X) := by
  intro i
  apply D.legal (T.legal (S.mem_level h (i+1)))
  rw [T.height_eq (S.mem_level h _)]
  exact T.growth _

theorem image_initial {X : RealSeq} (h : S.Path X) (n : ℕ) :
    initial (T.image X) (T.height n) = T.node (initial X n) := by
  have a := S.mem_level h n
  apply List.ext_getElem (by rw [initial_length,T.height_eq a])
  intro i hi hj
  simp only [initial,List.getElem_map,List.getElem_range,image]
  have b := S.mem_level h (i+1)
  have k : i < (T.node (initial X (i+1))).length := by
    rw [T.height_eq b]
    exact T.growth _
  unfold initial at k
  simp only [List.getD_eq_getElem?_getD,List.getElem?_eq_getElem k,Option.getD_some]
  rcases le_total (i+1) n with le|le
  · exact ((T.order b a).mpr (initial_prefix _ le)).getElem k
  · exact (((T.order a b).mpr (initial_prefix _ le)).getElem hj).symm

end Tree
end LIS
