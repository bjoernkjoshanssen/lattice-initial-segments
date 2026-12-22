module
public import LatticeInitialSegments.FactorCompiler
public import LatticeInitialSegments.DiagonalSearch

/-! Diagonalize directly on the factor from the current source back to
the saved source. The old projections occur on the output of that tree.
Only the separation test uses the moved labels. -/
@[expose] public section
namespace LIS
open Encodable

attribute [local instance] Diagonal.Task.lat Diagonal.Task.ord Diagonal.Task.latM Diagonal.Task.ordM

def Diagonal.Procedure (s : ℕ →. ℕ) :=
  ∀ i : Diagonal.Task, (∃ x y, i.T.Cert i.a i.b i.Ψ x y) →
    ∃ n ∈ s (encode i.ix), i.T.Cert i.a i.b i.Ψ (Diagonal.stem n) (Diagonal.query n)

namespace Guess.Condition
variable {A E F : Condition}

theorem Refines.subset (r : E.Refines F) {Y : RealSeq} (h : F.tree.Branch Y) :
    E.tree.Branch Y := by
  obtain ⟨X,hx,rfl⟩ := h
  obtain ⟨_,Q,e⟩ := r.image hx
  exact ⟨_,Q.image_path hx,e⟩

def Blocks (A E : Condition) (a b : Stage A.o) (Ψ : Functional) :=
  ∀ X, A.src.Path X → E.tree.Branch (A.tree.image X) →
    ¬ Ψ.Computes (project b X) (project a X)

theorem Blocks.mono {a b : Stage A.o} {Ψ : Functional} (h : A.Blocks E a b Ψ)
    (r : E.Refines F) : A.Blocks F a b Ψ :=
  fun X hx p => h X hx (r.subset p)

theorem block_stem {p : A.o <+: E.o} (Q : Tree E.src A.src (Stage.transition p))
    (e : ∀ x, E.src.Legal x → E.tree.node x = A.tree.node (Q.node x)) {a b : Stage A.o} {Ψ : Functional}
    {x : Word} {y : ℕ} (c : Q.Cert a b Ψ x y) :
    A.Blocks (E.restrict x c.1 0) a b Ψ := by
  rintro X hx ⟨Y,hy,g⟩
  have h : (E.src.shift x.length).Path Y := hy
  have eq : (Q.extend x c.1).image Y = X := by
    apply A.tree.image_inj ((Q.extend x c.1).image_path h) hx
    rw [← A.tree.comp_image _ h,← g]
    funext i
    change (A.tree.node (Q.node (x ++ initial Y (i+1)))).getD i 0 =
      (E.tree.node (x ++ initial Y (i+1))).getD i 0
    rw [e _ (E.src.append_legal c.1 ((E.src.shift _).legal_of_mem ((E.src.shift _).mem_level h _)))]
  exact Q.defeats a b Ψ c ⟨Y,h,eq⟩

/-- Input indices for the very factor used by a diagonal step. -/
def Uses (s : ℕ →. ℕ) (A E F : Condition) (a b : Stage A.o) (Ψ : Functional) :=
  ∃ (p : A.o <+: E.o) (Q : Tree E.src A.src (Stage.transition p)),
    (∀ x, E.src.Legal x → E.tree.node x = A.tree.node (Q.node x)) ∧
    ∃ z : Diagonal.Description, Index z.1 E.src.level ∧ Index z.2.1 Q.node ∧
      Index z.2.2.1 (A.src.tab.project a) ∧ Index z.2.2.2.1 (A.src.tab.project b) ∧
      Index z.2.2.2.2 Ψ.eval ∧ ∃ n ∈ s (encode z),
      ∃ c : Q.Cert a b Ψ (Diagonal.stem n) (Diagonal.query n),
        (E.restrict _ c.1 0).Refines F

theorem Uses.blocks {s : ℕ →. ℕ} {a b : Stage A.o} {Ψ : Functional}
    (h : Uses s A E F a b Ψ) : A.Blocks F a b Ψ := by
  obtain ⟨_,Q,e,_,_,_,_,_,_,_,_,c,r⟩ := h
  exact (block_stem Q e c).mono r

theorem Uses.mono {s : ℕ →. ℕ} {a b : Stage A.o} {Ψ : Functional} {G : Condition}
    (h : Uses s A E F a b Ψ) (r : F.Refines G) : Uses s A E G a b Ψ := by
  obtain ⟨p,Q,e,z,i,j,k,l,m,n,o,c,t⟩ := h
  exact ⟨p,Q,e,z,i,j,k,l,m,n,o,c,t.trans r⟩

abbrev InputD := Factor.Input × Node × ℕ × Word × Word

/-- A primitive recursive transformation of program descriptions prepares
the halting-oracle search. A legal pair of words and a failed comparison
at the current guess are the promises for this branch of (D). -/
theorem uniformD :
    ∃ f : InputD → Diagonal.Description, Primrec f ∧
      ∀ (s : ℕ →. ℕ), Diagonal.Procedure s → ∀ (i : Factor.Task) (e : ℕ) (x y : Word)
        (hx : Small i.A.o x) (hy : Small i.A.o y), ¬ Below i.E.o x y →
        ∃ n ∈ s (encode (f (i.ix,i.A.o,e,x,y))), ∃ l : i.E.src.Legal (Diagonal.stem n),
          Uses s i.A i.E (i.E.restrict _ l 0) (Stage.ofWord _ x hx) (Stage.ofWord _ y hy)
            (FiniteUse.numbered e) := by
  obtain ⟨fac,hfac,t⟩ := Factor.compile
  obtain ⟨proj,hproj,u⟩ := Label.compile
  obtain ⟨num,hnum,v⟩ := FiniteUse.compile
  let f := fun z : InputD =>
    (z.1.2.1,fac z.1,proj (z.2.1,z.2.2.2.1),proj (z.2.1,z.2.2.2.2),num z.2.2.1)
  have hf : Primrec f := by
    have o : Primrec (fun z : InputD => z.2.1) := .comp .fst .snd
    have xy : Primrec (fun z : InputD => z.2.2.2) := .comp .snd (.comp .snd .snd)
    exact (Primrec.fst.comp (.comp .snd .fst)).pair ((hfac.comp .fst).pair
      ((hproj.comp (o.pair (.comp .fst xy))).pair ((hproj.comp (o.pair (.comp .snd xy))).pair
        (hnum.comp (.comp .fst (.comp .snd .snd))))))
  refine ⟨f,hf,?_⟩
  intro s ok i e x y hx hy bad
  obtain ⟨p,Q,q,g⟩ := t i
  let a := Stage.ofWord _ x hx
  let b := Stage.ofWord _ y hy
  have ne : ¬ Stage.move p a ≤ Stage.move p b := by
    unfold a b
    rw [Stage.move_word,Stage.move_word,Stage.le_iff]
    exact bad
  have l := u ⟨_,x,hx⟩
  have r := u ⟨_,y,hy⟩
  let z := f (i.ix,i.A.o,e,x,y)
  let task : Diagonal.Task := {
    L := Stage i.E.o, M := Stage i.A.o, φ := Stage.transition p, src := i.E.src, dst := i.A.src,
    T := Q, a := a, b := b, Ψ := FiniteUse.numbered e, ix := z, levels := i.levels,
    nodes := q, left := l, right := r, functional := v e }
  obtain ⟨n,hn,c⟩ := ok task ((table i.E.o).diagonal_map i.E.c Q (a := a) (b := b) ne _)
  exact ⟨n,hn,c.1,p,Q,g,z,i.levels,q,l,r,v e,n,hn,c,refl _⟩

theorem diagonalize {s : ℕ →. ℕ} (ok : Diagonal.Procedure s) (r : A.Refines E)
    {x y : Word} (hx : Small A.o x) (hy : Small A.o y) (bad : ¬ Below E.o x y) (e : ℕ) :
    ∃ F : Condition, F.o = E.o ∧ E.Refines F ∧
      Uses s A E F (Stage.ofWord _ x hx) (Stage.ofWord _ y hy) (FiniteUse.numbered e) := by
  obtain ⟨l,hl⟩ := index_exists A.src.level_comp
  obtain ⟨n,hn⟩ := index_exists A.tree.computable
  obtain ⟨m,hm⟩ := index_exists E.src.level_comp
  obtain ⟨t,ht⟩ := index_exists E.tree.computable
  let i : Factor.Task := ⟨A,E,r,((l,n),m,t),hl,hn,hm,ht⟩
  obtain ⟨_,_,spec⟩ := uniformD
  obtain ⟨_,_,h,g⟩ := spec s ok i e x y hx hy bad
  exact ⟨E.restrict _ h 0,rfl,E.restrict_refines _ h 0,g⟩

end Guess.Condition
end LIS
