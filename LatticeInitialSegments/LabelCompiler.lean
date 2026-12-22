module
public import LatticeInitialSegments.Records

/-! Compile a projection from a guess and a word naming the label.
No numbering of an abstract finite type is required as an input. -/
@[expose] public section
namespace LIS.Guess
open Code

structure Label where
  o : Node
  x : Word
  small : Small o x

namespace Label

def ix (i : Label) := (i.o,i.x)
def k (i : Label) := Stage.ofWord i.o i.x i.small

def identifies (z : (Node × Word) × Data) (j : ℕ) :=
  j < get z.2.1 0 ∧ Same z.1.1 z.1.2 (row z.2.2 j)

theorem identifies_pr : PrimrecRel identifies := by
  have o : Primrec (fun z : ((Node × Word) × Data) × ℕ => z.1.1.1) :=
    .comp .fst (.comp .fst .fst)
  have x : Primrec (fun z : ((Node × Word) × Data) × ℕ => z.1.1.2) :=
    .comp .snd (.comp .fst .fst)
  have r : Primrec (fun z : ((Node × Word) × Data) × ℕ => row z.1.2.2 z.2) :=
    (Primrec.list_getD ([] : Word)).comp (.comp .snd (.comp .snd .fst)) .snd
  exact (Primrec.nat_lt.comp Primrec.snd (get_pr.comp (.comp .fst (.comp .snd .fst))
    (.const 0))).and ((belowPR o x r).and (belowPR o r x))

theorem identifies_iff (i : Label) (j : ℕ) :
    identifies (i.ix,data i.o) j ↔ j = ((table i.o).idx i.k).val := by
  constructor
  · rintro ⟨l,h⟩
    let u : Fin (get (code i.o) 0) := ⟨j,l⟩
    obtain ⟨a,e⟩ := represents i.o u
    have g : i.k = (table i.o).idx.symm u := ((same_iff i.small a).mp h).trans e
    rw [g,Equiv.apply_symm_apply]
  · rintro rfl
    obtain ⟨a,e⟩ := represents i.o ((table i.o).idx i.k)
    rw [Equiv.symm_apply_apply] at e
    exact ⟨Fin.isLt _,(same_iff i.small a).mpr e.symm⟩

theorem indexU : Uniform ix (fun i (_ : ℕ × ℕ) => ((table i.o).idx i.k).val) := by
  let R := fun (i : Label) (_ : ℕ × ℕ) j => identifies (i.ix,data i.o) j
  have a : Uniform ix (fun i (_ : (ℕ × ℕ) × ℕ) => i.ix) :=
    ⟨_,Computable.fst.partrec,fun _ _ => rfl⟩
  have h : Checks ix (fun i (z : (ℕ × ℕ) × ℕ) => R i z.1 z.2) :=
    (Checks.fixed identifies_pr).comp
      ((a.pair (Uniform.apply₁ data_comp a.left)).pair Uniform.input.right)
  obtain ⟨f,hf,g⟩ := Checks.search (R := R) h (fun i _ => ⟨_,(identifies_iff i _).mpr rfl⟩)
  have e : f = fun i (_ : ℕ × ℕ) => ((table i.o).idx i.k).val :=
    funext fun i => funext fun z => (identifies_iff i _).mp (g i z)
  exact e ▸ hf

theorem agreement : Checks ix (fun i (z : ℕ × ℕ) => (table i.o).unionTable.rel i.k z.1 z.2) := by
  have d : Uniform ix (fun i (_ : ℕ × ℕ) => code i.o) :=
    ⟨_,(Computable.fst.comp (data_comp.comp (.comp .fst .fst))).partrec,fun _ _ => rfl⟩
  obtain ⟨u,hu,e⟩ := d.pair (indexU.pair Uniform.input)
  let b := fun (i : Label) (z : ℕ × ℕ) => ((table i.o).query_spec i.k z.1 z.2).choose
  have ub : Uniform ix b := by
    refine ⟨_,hu.bind (g := fun _ a => query a) (query_partrec.comp Computable.snd),fun i z => ?_⟩
    rw [e,Part.bind_some]
    exact Part.eq_some_iff.mpr ((table i.o).query_spec i.k z.1 z.2).choose_spec.1
  obtain ⟨f,hf,g⟩ := Checks.eq ub (Uniform.constant 1)
  exact ⟨f,hf,fun i z => (g i z).trans ((table i.o).query_spec i.k z.1 z.2).choose_spec.2⟩

theorem repU : Uniform ix (fun i => (table i.o).unionTable.rep i.k) := by
  obtain ⟨f,⟨u,hu,e⟩,g⟩ := agreement
  let p := fun (z : (Node × Word) × ℕ) (y : ℕ) => u (z.1,z.2,y)
  have hp : Partrec₂ p := hu.comp ((Computable.fst.comp .fst).pair
    ((Computable.snd.comp .fst).pair .snd))
  refine ⟨_,Partrec.rfind hp,fun i x => Part.eq_some_iff.mpr (Nat.mem_rfind.mpr ⟨?_,?_⟩)⟩
  · unfold p
    rw [e]
    exact Part.mem_some_iff.mpr ((g i (x,(table i.o).unionTable.rep i.k x)).mpr ((table i.o).unionTable.rep_rel i.k x)).symm
  · intro y l
    unfold p
    rw [e]
    apply Part.mem_some_iff.mpr
    cases h : f i (x,y) with
    | false => rfl
    | true => exact (not_le_of_gt l ((table i.o).unionTable.rep_min ((g i (x,y)).mp h))).elim

theorem compile : ∃ f : Node × Word → Program, Primrec f ∧
    ∀ i : Label, Index (f i.ix) ((table i.o).unionTable.project i.k) :=
  repU.listMap.compile

end Label
end LIS.Guess
