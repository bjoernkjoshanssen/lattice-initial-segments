module
public import LatticeInitialSegments.SplittingTree

/-! Lemma 3.14. Both decoders have computable uses. The reverse
decoder must allow undefined finite answers on a candidate node. -/
@[expose] public section
namespace LIS
open scoped Computability

/-- A total selector, unconstrained when the list has no matching entry. -/
theorem selectMatch {A B : Type} [Primcodable A] [Primcodable B] [Inhabited A] [Inhabited B]
    {xs : A → List B} (hx : Computable xs) {R : A → B → Prop}
    (h : Checks (@id ℕ) (fun _ (z : A × B) => R z.1 z.2)) :
    ∃ f : A → B, Computable f ∧ ∀ a, (∃ b ∈ xs a, R a b) → f a ∈ xs a ∧ R a (f a) := by
  let ok := fun a b => (∃ v ∈ xs a, R a v) → b ∈ xs a ∧ R a b
  have test : Checks (@id ℕ) (fun _ (z : A × B) => ok z.1 z.2) :=
    ((Checks.any (R := fun _ a b => R a b) (.fixed hx) h).comp Uniform.input.left).imp
      ((Checks.member Uniform.input.right (.fixed (hx.comp .fst))).conj h)
  have existsOk (_ : ℕ) (a : A) : ∃ b, ok a b := by
    by_cases e : ∃ b ∈ xs a, R a b
    · obtain ⟨b,g⟩ := e
      exact ⟨b,fun _ => g⟩
    · exact ⟨default,fun g => (e g).elim⟩
  obtain ⟨f,hf,g⟩ := Checks.search (R := fun _ a b => ok a b) test existsOk
  exact ⟨f 0,hf.compute 0,g 0⟩

variable {L M : Type} [Lattice L] [BoundedOrder L] [Lattice M] [BoundedOrder M]
  {S : Space L} {D : Space M} {φ : Map M L} {T : Tree S D φ} {Ψ : Functional} {k : L}

theorem Functional.unique {X Y : RealSeq} (h : Ψ.Computes X Y) {n y a : ℕ}
    (e : Ψ.eval (y,initial X n) = some a) : a = Y y := by
  obtain ⟨m,g⟩ := h y
  rcases le_total n m with le|le
  · exact Option.some.inj ((Ψ.persists (initial_prefix _ le) e).symm.trans g)
  · exact Option.some.inj (e.symm.trans (Ψ.persists (initial_prefix _ le) g))

namespace Tree.Splitting
variable (h : T.Splitting Ψ k)
include h

theorem total_on_branch {G : RealSeq} (hg : S.Path G) : ∃ Y, Ψ.Computes (T.image G) Y := by
  have aux (y : ℕ) : ∃ a, Ψ.eval (y,initial (T.image G) (T.height (y+1))) = some a := by
    rw [T.image_initial hg]
    exact Option.ne_none_iff_exists'.mp (h.converges (S.mem_level hg (y+1)) y (by omega))
  choose Y e using aux
  exact ⟨Y,fun y => ⟨_,e y⟩⟩

theorem forward : ∃ F : Decoder, (∀ n, F.use n = n+1) ∧
    ∀ G Y, S.Path G → Ψ.Computes (T.image G) Y → F.computes (S.tab.proj k G) Y := by
  let xs := fun z : ℕ × Word => S.level (z.1+1)
  let R := fun (z : ℕ × Word) (x : Word) => S.tab.project k x = z.2
  obtain ⟨f,hf,e⟩ := selectMatch (xs := xs) (R := R)
    (S.level_comp.comp (Computable.succ.comp .fst))
    (Checks.eq (.fixed ((S.project_comp k).comp .snd)) Uniform.input.left.right)
  let read := fun (n : ℕ) (w : Word) => (Ψ.eval (n,T.node (f (n,w)))).getD 0
  have hr : Computable₂ read := Computable.option_getD
    (Ψ.comp.comp (Computable.fst.pair (T.computable.comp hf))) (.const 0)
  refine ⟨⟨Nat.succ,read,Computable.succ,hr⟩,fun _ => rfl,?_⟩
  intro G Y hg hy n
  let z := (n,initial (S.tab.proj k G) (n+1))
  have hx := S.mem_level hg (n+1)
  obtain ⟨hfz,eq⟩ := e z ⟨_,hx,S.tab.project_initial _ _ _⟩
  have same : S.tab.project k (f z) = S.tab.project k (initial G (n+1)) :=
    eq.trans (S.tab.project_initial _ _ _).symm
  have g := h.converges hx n (Nat.lt_succ_self n)
  have ans : Ψ.eval (n,T.node (f z)) = Ψ.eval (n,T.node (initial G (n+1))) :=
    by_contra fun ne => h.agrees hfz hx same
      ⟨n,h.converges hfz n (Nat.lt_succ_self n),g,ne⟩
  change (Ψ.eval (n,T.node (f z))).getD 0 = Y n
  obtain ⟨a,ha⟩ := Option.ne_none_iff_exists'.mp g
  rw [ans,ha]
  exact Functional.unique hy (n := T.height (n+1)) (by rw [T.image_initial hg]; exact ha)

omit h in
private theorem matching (T : Tree S D φ) (Ψ : Functional) :
    Checks (@id ℕ) (fun _ (z : (ℕ × Word) × Word) =>
      ∀ y ∈ List.range (T.node z.2).length, Ψ.eval (y,T.node z.2) ≠ none →
        Ψ.eval (y,T.node z.2) = some (z.1.2.getD y 0)) := by
  have val : Computable (fun z : ((ℕ × Word) × Word) × ℕ => Ψ.eval (z.2,T.node z.1.2)) :=
    Ψ.comp.comp (Computable.snd.pair (T.computable.comp (.comp .snd .fst)))
  apply Checks.each
  · exact .fixed (Primrec.list_range.to_comp.comp
      (Computable.list_length.comp (T.computable.comp .snd)))
  · exact (Checks.eq (.fixed val) (.constant none)).neg.imp
      (Checks.eq (.fixed val) (.fixed (Primrec.option_some.to_comp.comp
        ((Primrec.list_getD 0).to_comp.comp (.comp .snd (.comp .fst .fst)) .snd))))

theorem backward : ∃ F : Decoder, (∀ n, F.use n = T.height (n+1)) ∧
    ∀ G Y, S.Path G → Ψ.Computes (T.image G) Y → F.computes Y (S.tab.proj k G) := by
  let xs := fun z : ℕ × Word => S.level (z.1+1)
  let R := fun (z : ℕ × Word) (x : Word) =>
    ∀ y ∈ List.range (T.node x).length, Ψ.eval (y,T.node x) ≠ none →
      Ψ.eval (y,T.node x) = some (z.2.getD y 0)
  obtain ⟨f,hf,e⟩ := selectMatch (xs := xs) (R := R)
    (S.level_comp.comp (Computable.succ.comp .fst)) (matching T Ψ)
  let read := fun (n : ℕ) (w : Word) => (S.tab.project k (f (n,w))).getD n 0
  have hr : Computable₂ read :=
    (Primrec.list_getD 0).to_comp.comp ((S.project_comp k).comp hf) .fst
  refine ⟨⟨_,read,T.height_comp.comp Computable.succ,hr⟩,fun _ => rfl,?_⟩
  intro G Y hg hy n
  let z := (n,initial Y (T.height (n+1)))
  let x := initial G (n+1)
  have hx : x ∈ S.level (n+1) := S.mem_level hg _
  have trueRow : R z x := by
    intro y mem ne
    have b := List.mem_range.mp mem
    rw [T.height_eq hx] at b
    obtain ⟨a,ha⟩ := Option.ne_none_iff_exists'.mp ne
    have v := Functional.unique hy (n := T.height (n+1)) (a := a) (y := y)
      (by rw [T.image_initial hg]; exact ha)
    rw [ha,v,initial_get _ b]
  obtain ⟨hfz,g⟩ := e z ⟨x,hx,trueRow⟩
  have eq : S.tab.project k (f z) = S.tab.project k x := by
    by_contra bad
    obtain ⟨y,a,b,ne⟩ := h.separates hfz hx bad
    obtain ⟨v,hv⟩ := Option.ne_none_iff_exists'.mp a
    have bound := Ψ.bound hv
    have bound' := bound
    rw [T.lengths hfz hx] at bound'
    exact ne ((g y (List.mem_range.mpr bound) a).trans
      (trueRow y (List.mem_range.mpr bound') b).symm)
  change (S.tab.project k (f z)).getD n 0 = _
  rw [eq,S.tab.project_initial,initial_get _ (Nat.lt_succ_self n)]

theorem lemma314 {G : RealSeq} (hg : S.Path G) :
    ∃ Y, Ψ.Computes (T.image G) Y ∧ oracle Y ≡ᵀ oracle (S.tab.proj k G) := by
  obtain ⟨Y,hy⟩ := h.total_on_branch hg
  obtain ⟨_,_,f⟩ := h.forward
  obtain ⟨_,_,g⟩ := h.backward
  exact ⟨Y,hy,Decoder.reduces (f G Y hg hy),Decoder.reduces (g G Y hg hy)⟩

end Tree.Splitting
end LIS
