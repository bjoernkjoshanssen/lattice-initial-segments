module
public import LatticeInitialSegments.LeastLabel

/-! The splitting prolongation in Lemma 3.15. Move a split above a single
stem to a split between two prescribed stems, extending the whole alphabet
by congruence-preserving blocks of one length. -/
@[expose] public section
namespace LIS
variable {L : Type} [Lattice L] [BoundedOrder L] [Finite L]

theorem Table.greatest_agreement {A : Type} (S : Table L A) (p q : A) :
    ∃ m : L, ∀ j, S.rel j p q ↔ j ≤ m :=
  finite_principal (L := OrderDual L) {j | S.rel (OrderDual.ofDual j) p q} (S.laws.zero p q)
    (fun k hk l hl => (S.laws.join k l p q).mpr ⟨hk,hl⟩)
    (fun e h => S.antitone e h)

namespace Code.Presentation
variable [Nontrivial L] {M : Type} [Lattice M] [BoundedOrder M]
  {d : ℕ} {P : Presentation L d} {c : Schedule}
  {D : Space M} {φ : Map M L} {T : Tree (P.alphabet c) D φ} {Ψ : Functional} {r : Cut}

theorem delayed_split (stable : Stable T Ψ r) {s : Word} (hs : (P.tailSpace c r).Legal s)
    {p q : ℕ} {k : L} (least : ∀ j, j ∈ K T Ψ r ↔ k ≤ j) (diff : ¬ P.unionTable.rel k p q) :
    ∃ x v y, Split T Ψ (descend r (s,1)) (⊥ : L) (x,v,y) ∧
      ∀ j, P.unionTable.rel j p q → P.unionTable.project j x = P.unionTable.project j v := by
  obtain ⟨m,hm⟩ := P.unionTable.greatest_agreement p q
  have no : m ∉ K T Ψ (descend r (s,1)) := by
    rw [← stable _ hs,least,← hm]
    exact diff
  obtain ⟨⟨x,v,y⟩,h⟩ := not_forall.mp no
  obtain ⟨a,b,e,g⟩ := not_not.mp h
  obtain ⟨len,f⟩ := (P.unionTable.project_eq m x v).mp e
  have eq (j : L) (le : j ≤ m) : P.unionTable.project j x = P.unionTable.project j v :=
    (P.unionTable.project_eq _ _ _).mpr
      ⟨len,fun i hi => P.unionTable.antitone le (f i hi)⟩
  exact ⟨x,v,y,⟨a,b,eq _ bot_le,g⟩,fun j hj => eq j ((hm j).mp hj)⟩

def Prolongs (P : Presentation L d) (S : Space L) (n m : ℕ) (f : P.Letter n → Word) :=
  (∀ a b, (f a).length = (f b).length) ∧
  (∀ (w : Word), S.Legal w → w.length = m → ∀ a, S.Legal (w ++ f a)) ∧
  ∀ (j : L) (a b : P.Letter n), P.unionTable.rel j a.val b.val →
    P.unionTable.project j (f a) = P.unionTable.project j (f b)

theorem splitting_prolongation (hr : (P.alphabet c).Legal r.1)
    (ht : (subtree T r hr).Total Ψ) (stable : Stable T Ψ r)
    {k : L} (least : ∀ j, j ∈ K T Ψ r ↔ k ≤ j)
    {s t : Word} (hs : (P.tailSpace c r).Legal s) (ht' : (P.tailSpace c r).Legal t)
    (len : t.length = s.length) {n : ℕ}
    (bound : n + 1 ≤ (c.after r.1.length r.2).stage s.length)
    (p q : P.Letter n) (diff : ¬ P.unionTable.rel k p.val q.val) :
    ∃ f y, P.Prolongs (P.tailSpace c r) n s.length f ∧
      Ψ.eval (y,(subtree T r hr).node (s ++ f p)) ≠ none ∧
      Ψ.eval (y,(subtree T r hr).node (t ++ f q)) ≠ none ∧
      Ψ.eval (y,(subtree T r hr).node (s ++ f p)) ≠
        Ψ.eval (y,(subtree T r hr).node (t ++ f q)) := by
  let b := c.after r.1.length r.2
  let S := P.tailSpace c r
  let U := subtree T r hr
  let N := fun i => b.stage (s.length+i) - 1
  obtain ⟨x,v,y,⟨hx,hv,e,ax,av,ne⟩,eq⟩ := delayed_split stable hs least diff
  have gx := P.below c (q := (s,1)) hs hx
  have gv := P.below c (q := (s,1)) hs hv
  have lv := ((P.unionTable.project_eq ⊥ x v).mp e).1.symm
  have le (i : ℕ) (_ : i < x.length) : n ≤ N i :=
    Nat.le_sub_of_add_le (bound.trans (b.mono (Nat.le_add_right _ i)))
  obtain ⟨f,g,h,hf,hg,hh,u,w,z,j⟩ := P.stringHom N p q
    ((tail_fits c r s x).mp hx) ((tail_fits c r s v).mp hv) le eq
  have pos : 1 ≤ b.stage s.length := (Nat.le_add_left 1 n).trans bound
  have const : P.Block n (fun i => N i+1) x.length (fun _ => v) :=
    ⟨fun _ => by rw [← j]; exact hh.1 q,fun _ _ _ _ => rfl⟩
  let A := fun a : Word => Ψ.eval (y,U.node a)
  have ends : A (s ++ x) ≠ none ∧ A (s ++ v) ≠ none ∧ A (s ++ x) ≠ A (s ++ v) := by
    simp only [descend,List.append_assoc] at ax av ne
    exact ⟨ax,av,ne⟩
  obtain ⟨ν,good⟩ := Tree.commonLevel ht y (s.length + x.length)
  let B := fun a d : Word => A ((a ++ d) ++ ν)
  by_contra fail
  have edge {F : P.Letter n → Word} (ok : P.Block n (fun i => N i+1) x.length F) :
      B s (F p) = B t (F q) := by
    have legal (a : P.Letter n) (o : Word) (ho : S.Legal o) (lo : o.length = s.length) :=
      good (o ++ F a) (S.replace_stem (room hs pos (ok.1 a).2) ho lo.symm)
        (by simp [lo,(ok.1 a).1])
    by_contra bad
    apply fail
    refine ⟨fun a => F a ++ ν,y,⟨?_,?_,?_⟩,?_,?_,?_⟩
    · intro a d
      simp only [List.length_append,(ok.1 a).1,(ok.1 d).1]
    · intro o ho lo a
      rw [← List.append_assoc]
      exact (legal a o ho lo).1
    · intro l a d ad
      have same := ok.2 l a d ad
      simp only [Table.project,List.map_append] at same ⊢
      rw [same]
    · rw [← List.append_assoc]
      exact (legal p s hs rfl).2.1
    · rw [← List.append_assoc]
      exact (legal q t ht' len).2.1
    · simp only [← List.append_assoc]
      exact bad
  have first := edge hf
  have second := edge hg
  have third := edge hh
  have last : B s v = B t v := edge const
  rw [u,w] at first
  rw [z] at second
  rw [j] at third
  have start : B s x = A (s ++ x) := (good _ gx (List.length_append)).2.2 ends.1
  have finish : B s v = A (s ++ v) :=
    (good _ gv (by simp [lv])).2.2 ends.2.1
  exact ends.2.2 (start.symm.trans (first.trans (second.symm.trans
    (third.trans (last.symm.trans finish)))))

end Code.Presentation
end LIS
