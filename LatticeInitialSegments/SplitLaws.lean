module
public import LatticeInitialSegments.SplitCertificate

/-! Exact correspondence between the finite tests and the mathematical
requirements on a factor tree. -/
@[expose] public section
namespace LIS.Guess.Split

variable (i : Task) (s : Schedule)
local notation "S" => alphabet i.E.o s
local notation "idMap" => Map.ident (Stage i.E.o)

def Outcome (Q : Tree S i.E.src idMap) (a : Answer) :=
  (a.1 = false → ∀ x, (S).Legal x → i.Ψ.eval (a.2.1,i.E.tree.node (Q.node x)) = none) ∧
  (a.1 = true → (i.E.tree.comp Q).Splitting i.Ψ (label i.E.o a.2.2))

theorem laws_of_tree (Q : Tree S i.E.src idMap) (a : Answer) (out : Outcome i s Q a) :
    ∀ n x y j, laws i S Q.node a n x y j := by
  intro n x y j hx
  refine ⟨Q.legal hx,fun h => out.1 h _ hx,fun h l => (out.2 h).converges hx n l,?_⟩
  intro hy
  refine ⟨Q.order hx hy,fun eq => ?_⟩
  have h : y ∈ (S).level x.length := by rw [eq]; exact hy
  refine ⟨Q.lengths hx h,Q.transfer (label i.E.o j) hx h,fun b => ?_⟩
  exact ⟨(out.2 b).agrees hx h,fun f => Classical.byContradiction fun g => f ((out.2 b).separates hx h g)⟩

theorem tree_of_laws (q : Word → Word) (hq : Computable q) (a : Answer)
    (h : ∀ n x y j, laws i S q a n x y j) :
    ∃ Q : Tree S i.E.src idMap, Q.node = q ∧ Outcome i s Q a := by
  let Q : Tree S i.E.src idMap := {
    node := q
    computable := hq
    legal := fun hx => (h 0 _ [] [] ((S).legal_of_mem hx)).1
    order := fun hx hy => ((h 0 _ _ [] ((S).legal_of_mem hx)).2.2.2 ((S).legal_of_mem hy)).1
    lengths := fun hx hy => (((h 0 _ _ [] ((S).legal_of_mem hx)).2.2.2
      ((S).legal_of_mem hy)).2 (((S).length_of_mem hx).trans ((S).length_of_mem hy).symm)).1
    transfer := by
      intro k n x y hx hy
      have u := (((h 0 x y k.rep ((S).legal_of_mem hx)).2.2.2 ((S).legal_of_mem hy)).2
        (((S).length_of_mem hx).trans ((S).length_of_mem hy).symm)).2.1
      simp only [πw,label_rep] at u
      exact u }
  refine ⟨Q,rfl,fun b x hx => (h 0 x [] [] hx).2.1 b,fun b => ?_⟩
  constructor
  · intro n x hx y l
    exact (h y x [] [] ((S).legal_of_mem hx)).2.2.1 b (by rw [(S).length_of_mem hx]; exact l)
  · intro n x y hx hy e
    exact ((((h 0 x y [] ((S).legal_of_mem hx)).2.2.2 ((S).legal_of_mem hy)).2
      (((S).length_of_mem hx).trans ((S).length_of_mem hy).symm)).2.2 b).mp e
  · intro n x y hx hy e
    apply Classical.byContradiction
    exact fun d => e (((((h 0 x y [] ((S).legal_of_mem hx)).2.2.2 ((S).legal_of_mem hy)).2
      (((S).length_of_mem hx).trans ((S).length_of_mem hy).symm)).2.2 b).mpr d)

theorem captures (Q : Tree S i.E.src idMap) (a : Answer) (out : Outcome i s Q a) :
    Condition.Captures ⟨i.E.o,s,i.E.tree.comp Q⟩ i.Ψ := by
  intro X h Y g
  cases flag : a.1 with
  | false =>
    obtain ⟨m,hm⟩ := g a.2.1
    let T := i.E.tree.comp Q
    obtain ⟨x,hx,l⟩ := T.branch_longer (Y := T.image X) ⟨X,h,rfl⟩ m
    have ne := (out.1 flag _ hx).symm.trans (i.Ψ.persists l hm)
    contradiction
  | true =>
    obtain ⟨Z,hz,e⟩ := (out.2 flag).lemma314 h
    have eq : Y = Z := by
      funext y
      obtain ⟨_,u⟩ := g y
      exact Functional.unique hz u
    subst Y
    exact ⟨_,degree_eq e⟩

end LIS.Guess.Split
