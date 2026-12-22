module
public import LatticeInitialSegments.Delay
public import LatticeInitialSegments.Functional

/-! Lemma 3.6. A certificate consists of a legal stem and a coordinate
where no finite extension can give the correct answer. -/
@[expose] public section
namespace LIS

structure Functional where
  eval : ℕ × Word → Option ℕ
  comp : Computable eval
  bound : ∀ {n w a}, eval (n,w) = some a → n < w.length
  persists : ∀ {n w v a}, w <+: v → eval (n,w) = some a → eval (n,v) = some a

def Functional.Computes (Ψ : Functional) (X Y : RealSeq) :=
  ∀ y, ∃ n, Ψ.eval (y,initial X n) = some (Y y)

theorem Decoder.eval_computable (D : Decoder) : Computable D.eval := by
  have g : Uniform (fun _ : ℕ => (0 : ℕ)) (fun _ => D.eval) :=
    Uniform.functional (D := fun _ : ℕ => D) (.fixed D.use_comp) (.fixed D.read_comp)
  obtain ⟨f,hf,e⟩ := g
  exact (hf.comp ((Computable.const 0).pair Computable.id)).of_eq_tot
    (fun x => Part.eq_some_iff.mp (e 0 x))

def Decoder.functional (D : Decoder) : Functional where
  eval := D.eval
  comp := D.eval_computable
  bound h := (D.eval_bound h).1
  persists := fun h g => D.persistent h g

theorem Decoder.functional_computes {D : Decoder} {X Y : RealSeq} (h : D.computes X Y) :
    D.functional.Computes X Y :=
  fun y => (Decoder.realizes h y (Y y)).mpr rfl

variable {L : Type} [Lattice L] [BoundedOrder L] {M : Type} [Lattice M] [BoundedOrder M]
  {S : Space L} {D : Space M} {φ : Map M L}

theorem prefix_get {x y : Word} (e : x <+: y) {i : ℕ} (h : i < x.length) :
    x.getD i 0 = y.getD i 0 := by
  obtain ⟨z,rfl⟩ := e
  simp only [List.getD_eq_getElem?_getD,List.getElem?_append_left h]

namespace Tree
variable (T : Tree S D φ) (a b : M) (Ψ : Functional)

def Cert (x : Word) (y : ℕ) : Prop :=
  S.Legal x ∧ y < (T.node x).length ∧
    ∀ z : Word, S.Legal (x ++ z) →
      Ψ.eval (y,D.tab.project b (T.node (x ++ z))) ≠ some ((D.tab.project a (T.node x)).getD y 0)

theorem defeats {x : Word} {y : ℕ} (g : T.Cert a b Ψ x y)
    {Y : RealSeq} (h : (T.extend x g.1).Branch Y) :
    ¬ Ψ.Computes (D.tab.proj b Y) (D.tab.proj a Y) := by
  intro bad
  obtain ⟨m,hm⟩ := bad y
  obtain ⟨z,hz,e⟩ := (T.extend x g.1).branch_longer h m
  apply g.2.2 z ((S.prepend x g.1).legal hz)
  have ans : (D.tab.project a (T.node x)).getD y 0 = D.tab.proj a Y y := by
    have r := congrArg (D.tab.project a) (T.extend_root g.1 h)
    rw [D.tab.project_initial] at r
    rw [← r,initial_get _ g.2.1]
  rw [ans]
  rw [← D.tab.project_initial] at hm
  exact Ψ.persists (e.map _) hm

theorem cert_of_split {p q : ℕ} (hp : S.Legal [p]) (hq : S.Legal [q])
    (eb : S.tab.rel (φ.toFun b) p q) (ea : ¬ S.tab.rel (φ.toFun a) p q) :
    ∃ x y, T.Cert a b Ψ x y := by
  classical
  have sep : D.tab.project a (T.node [p]) ≠ D.tab.project a (T.node [q]) := by
    intro h
    have e := (T.transfer a hp hq).mp h
    exact ea ((S.tab.rep_eq _ _ _).mp (by simpa [Table.project] using e))
  have len := T.lengths hp hq
  obtain ⟨y,hy,ne⟩ : ∃ y < (T.node [p]).length,
      (D.tab.project a (T.node [p])).getD y 0 ≠ (D.tab.project a (T.node [q])).getD y 0 := by
    by_contra! g
    apply sep
    apply List.ext_getElem (by simp [Table.project,len])
    intro i hi hj
    have l : i < (T.node [p]).length := by simpa [Table.project] using hi
    simpa only [List.getD_eq_getElem?_getD,List.getElem?_eq_getElem hi,
      List.getElem?_eq_getElem hj,Option.getD_some] using g i l
  by_cases h : ∃ z : Word, S.Legal ([p] ++ z) ∧
      Ψ.eval (y,D.tab.project b (T.node ([p] ++ z))) =
        some ((D.tab.project a (T.node [p])).getD y 0)
  · obtain ⟨z,hz,found⟩ := h
    have g := S.replace_stem hz hq rfl
    have eq := (T.transfer b hz (show [q] ++ z ∈ S.level ([p] ++ z).length from g)).mpr
      (by simp [Table.project,(S.tab.rep_eq (φ.toFun b) p q).mpr eb])
    rw [eq] at found
    have stem := (T.order hq g).mpr (show [q] <+: [q] ++ z from ⟨z,rfl⟩)
    have hyq : y < (T.node [q]).length := len ▸ hy
    refine ⟨[q] ++ z,y,g,lt_of_lt_of_le hyq stem.length_le,?_⟩
    intro w hw correct
    have e := (T.order g hw).mpr (show [q] ++ z <+: [q] ++ z ++ w from ⟨w,rfl⟩)
    apply ne
    exact (Option.some.inj ((Ψ.persists (e.map _) found).symm.trans correct)).trans
      (prefix_get (stem.map (D.tab.rep a)) (by simpa using hyq)).symm
  · exact ⟨[p],y,hp,hy,fun z hz e => h ⟨z,hz,e⟩⟩

end Tree

namespace Code.Presentation
variable [Finite L] [Nontrivial L] {d : ℕ} (P : Presentation L d) (c : Schedule)

/-- Every stage separates, so the first source coordinate already suffices. -/
theorem diagonal_map (T : Tree (P.alphabet c) D φ) {a b : M}
    (bad : ¬ φ.toFun a ≤ φ.toFun b) (Ψ : Functional) : ∃ x y, T.Cert a b Ψ x y := by
  obtain ⟨p,q,h,g⟩ := P.separates_stage (c.stage 0) _ _ bad
  have legal (i : Fin (size (P.seq (c.stage 0)))) : (P.alphabet c).Legal [i.val] := by
    apply ((P.alphabet c).legal_iff _).mpr
    intro j hj
    have eq : j = 0 := by simpa using hj
    subst j
    exact i.isLt
  let f := P.intoUnion (c.stage 0)
  exact T.cert_of_split a b Ψ (legal p) (legal q) ((f.exact_rel (φ.toFun b) p q).mpr h)
    (fun e => g ((f.exact_rel (φ.toFun a) p q).mp e))

theorem diagonal {A : Space L} (T : Tree (P.alphabet c) A (Map.ident L)) {a b : L}
    (bad : ¬ a ≤ b) (Ψ : Functional) : ∃ x y, T.Cert a b Ψ x y :=
  P.diagonal_map c T (a := a) (b := b) bad Ψ

end Code.Presentation
end LIS
