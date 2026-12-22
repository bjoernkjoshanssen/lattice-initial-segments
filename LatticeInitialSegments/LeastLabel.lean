module
public import LatticeInitialSegments.CommonSuffix

/-! Lemma 3.12. Totality and stability make K a principal filter. -/
@[expose] public section
namespace LIS

theorem Tree.commonLevel {L M : Type} [Lattice L] [BoundedOrder L] [Lattice M] [BoundedOrder M]
    {S : Space L} {D : Space M} {φ : Map M L} {U : Tree S D φ} {Ψ : Functional}
    (ht : U.Total Ψ) (y n : ℕ) :
    ∃ z, ∀ x : Word, S.Legal x → x.length = n →
      S.Legal (x ++ z) ∧ Ψ.eval (y,U.node (x ++ z)) ≠ none ∧
      (Ψ.eval (y,U.node x) ≠ none → Ψ.eval (y,U.node (x ++ z)) = Ψ.eval (y,U.node x)) := by
  obtain ⟨z,h,g⟩ := U.commonSuffix Ψ ht y n (S.level n)
    (fun _ hx => ⟨S.legal_of_mem hx,S.length_of_mem hx⟩)
  refine ⟨z,fun x hx e => ⟨h x hx e,g x ?_,U.persists Ψ hx (h x hx e)⟩⟩
  rw [← e]
  exact hx

theorem finite_principal {L : Type} [Lattice L] [BoundedOrder L] [Finite L]
    (A : Set L) (top : ⊤ ∈ A) (meet : ∀ k ∈ A, ∀ l ∈ A, k ⊓ l ∈ A)
    (up : ∀ {k l}, k ≤ l → k ∈ A → l ∈ A) :
    ∃ k, ∀ l, l ∈ A ↔ k ≤ l := by
  classical
  let _ := Fintype.ofFinite L
  have aux (s : Finset L) : ∃ k ∈ A, ∀ l ∈ s, l ∈ A → k ≤ l := by
    induction s using Finset.induction_on with
    | empty => exact ⟨⊤,top,by simp⟩
    | insert a s _ ih =>
      obtain ⟨k,hk,h⟩ := ih
      by_cases ha : a ∈ A
      · refine ⟨k ⊓ a,meet k hk a ha,fun l hl g => ?_⟩
        rcases Finset.mem_insert.mp hl with rfl|e
        · exact inf_le_right
        · exact inf_le_left.trans (h l e g)
      · refine ⟨k,hk,fun l hl g => ?_⟩
        rcases Finset.mem_insert.mp hl with rfl|e
        · exact (ha g).elim
        · exact h l e g
  obtain ⟨k,hk,h⟩ := aux Finset.univ
  exact ⟨k,fun l => ⟨h l (Finset.mem_univ _),fun e => up e hk⟩⟩

namespace Code.Presentation
variable {L M : Type} [Lattice L] [BoundedOrder L] [Finite L] [Nontrivial L]
  [Lattice M] [BoundedOrder M] {d : ℕ} {P : Presentation L d} {c : Schedule}
  {D : Space M} {φ : Map M L} {T : Tree (P.alphabet c) D φ} {Ψ : Functional} {r : Cut}

theorem K_meet (hr : (P.alphabet c).Legal r.1) (ht : (subtree T r hr).Total Ψ)
    (stable : Stable T Ψ r) {k l : L} (hk : k ∈ K T Ψ r) (hl : l ∈ K T Ψ r) :
    k ⊓ l ∈ K T Ψ r := by
  let b := c.after r.1.length r.2
  let S := P.tailSpace c r
  obtain ⟨m,hm⟩ := b.cofinal 1
  let s := initial (fun _ => 0) m
  have hs : S.Legal s := S.legal_of_mem (S.zero_mem m)
  have pos : 1 ≤ b.stage s.length := by simpa [s] using hm
  rw [stable (s,1) hs]
  rintro ⟨x,v,y⟩ ⟨hx,hv,e,ax,av,ne⟩
  change (P.tailSpace c (descend r (s,1))).Legal x at hx
  change (P.tailSpace c (descend r (s,1))).Legal v at hv
  change P.unionTable.project _ x = P.unionTable.project _ v at e
  obtain ⟨a,u,t,ha,hu,ht',e₁,e₂,e₃,e₄⟩ := P.stringMeet _
    ((tail_fits c r s x).mp hx) ((tail_fits c r s v).mp hv) k l e
  have ga := room hs pos ha
  have gu := room hs pos hu
  have gt := room hs pos ht'
  have gx := P.below c (q := (s,1)) hs hx
  have gv := P.below c (q := (s,1)) hs hv
  let U := subtree T r hr
  let A := fun w : Word => Ψ.eval (y,U.node (s ++ w))
  have ends : A x ≠ none ∧ A v ≠ none ∧ A x ≠ A v := by
    simp only [descend,List.append_assoc] at ax av ne
    exact ⟨ax,av,ne⟩
  obtain ⟨z,hz⟩ := Tree.commonLevel ht y (s.length + x.length)
  let B := fun w : Word => Ψ.eval (y,U.node ((s ++ w) ++ z))
  have good (w : Word) (hw : S.Legal (s ++ w)) (len : x.length = w.length) :=
    hz (s ++ w) hw (by simp [len])
  have edge {j : L} (hj : j ∈ K T Ψ r) {w w' : Word}
      (hw : S.Legal (s ++ w)) (hw' : S.Legal (s ++ w'))
      (f : P.unionTable.project j w = P.unionTable.project j w') (len : x.length = w.length) :
      B w = B w' ∧ x.length = w'.length := by
    have len' := len.trans ((P.unionTable.project_eq _ _ _).mp f).1
    have g := good w hw len
    have g' := good w' hw' len'
    refine ⟨same_answer hr hj g.1 g'.1 ?_ g.2.1 g'.2.1,len'⟩
    simp only [Table.project,List.map_append] at f ⊢
    rw [f]
  obtain ⟨f₁,l₁⟩ := edge hk gx ga e₁ rfl
  obtain ⟨f₂,l₂⟩ := edge hl ga gu e₂ l₁
  obtain ⟨f₃,l₃⟩ := edge hk gu gt e₃ l₂
  obtain ⟨f₄,l₄⟩ := edge hl gt gv e₄ l₃
  exact ends.2.2 (((good x gx rfl).2.2 ends.1).symm.trans (f₁.trans (f₂.trans
    (f₃.trans (f₄.trans ((good v gv l₄).2.2 ends.2.1))))))

theorem lemma312 (hr : (P.alphabet c).Legal r.1) (ht : (subtree T r hr).Total Ψ)
    (stable : Stable T Ψ r) : ∃ k, ∀ l, l ∈ K T Ψ r ↔ k ≤ l :=
  finite_principal _ (top_mem_K T Ψ r) (fun _ h _ g => K_meet hr ht stable h g)
    (fun e h => K_upper T Ψ r e h)

end Code.Presentation
end LIS
