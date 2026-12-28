module
public import LatticeInitialSegments.StageChecks

/-! Compile the two witness tests uniformly. Their codes can be stored
in the monitored history even if the current lattice later changes. -/
@[expose] public section
namespace LIS.Full.Splitting
open Guess Query Dialogue Encodable
attribute [local instance] coding

private theorem prefixU : Checks (@id Node) (fun _ (x : List Rows × Source × Word × ℕ × Answer) =>
    atPrefix x.1 x.2.1 x.2.2.1 x.2.2.2.1 x.2.2.2.2) := by
  obtain ⟨f,h,e⟩ := prefix_check
  exact ⟨fun _ => f 0,.fixed (h.compute 0),fun _ => e 0⟩

theorem convergenceU :
    Checks (@id Node) (fun o (x : Convergence × List Rows × Answer) =>
      convergence (table o) x.1 x.2.1 x.2.2) := by
  have x : Uniform (@id Node) (fun _ => @id (Convergence × List Rows × Answer)) := .input
  have q := x.left
  have a := x.right.right
  exact (tail.comp (q.right.left.pair a.left)).conj
    (prefixU.comp (x.right.left.pair (q.left.pair
      (q.right.left.left.pair (q.right.right.pair a)))))

noncomputable def splitData (o : Node) (q : Query.Splitting ℕ) : Query.Splitting (Stage o) :=
  (q.1,q.2.1,element o q.2.2)

theorem splittingU :
    Checks (@id Node) (fun o (x : Query.Splitting ℕ × List Rows × Query.Pair) =>
      splitting (table o) (splitData o x.1) x.2.1 x.2.2) := by
  have x : Uniform (@id Node) (fun _ => @id (Query.Splitting ℕ × List Rows × Query.Pair)) := .input
  have q := x.left
  have r := q.right.left.pair (Uniform.constant 2)
  have s := x.right.right.right.left
  have t := x.right.right.right.right
  have z := x.right.right.left
  have same := Checks.eq (projectU q.right.right s.left) (projectU q.right.right t.left)
  have diff := (Checks.eq s.right.left t.right.left).neg
  have f := prefixU.comp (x.right.left.pair (q.left.pair (q.right.left.pair (z.pair s))))
  have g := prefixU.comp (x.right.left.pair (q.left.pair (q.right.left.pair (z.pair t))))
  exact (tail.comp (r.pair s.left)).conj ((tail.comp (r.pair t.left)).conj
    (same.conj (diff.conj (f.conj g))))

theorem compile {Q W : Type} [Primcodable Q] [Primcodable W]
    {test : Node → Q → List Rows → W → Prop}
    (check : Checks (@id Node) (fun o (x : Q × List Rows × W) => test o x.1 x.2.1 x.2.2)) :
    ∃ c : Node → Program, Primrec c ∧ ∀ o, Accepts (c o) (test o) := by
  obtain ⟨f,h,e⟩ := check
  obtain ⟨c,hc,spec⟩ := h.compile
  refine ⟨c,hc,fun o q l w => ?_⟩
  rw [show (c o).eval (encode (q,l,w)) = Part.some (encode (f o (q,l,w))) from spec o _,
    Part.mem_some_iff,encode_injective.eq_iff,eq_comm]
  exact e _ _

theorem monitors : ∃ c : Node → Codes, Primrec c ∧ ∀ o, CorrectCodes (table o) (c o) := by
  obtain ⟨c,hc,split⟩ := Splitting.compile
    (test := fun o q => splitting (table o) (splitData o q)) splittingU
  obtain ⟨d,hd,conv⟩ := Splitting.compile
    (test := fun o => convergence (table o)) convergenceU
  refine ⟨_,hc.pair hd,fun o => ⟨?_,conv o⟩⟩
  rintro ⟨src,s,k⟩ l w
  have h := split o (src,s,num k) l w
  simp only [splitData,element_num,encode_prod_val,encode_nat] at h
  simp only [encode_prod_val,encode_eq]
  exact h

end LIS.Full.Splitting
