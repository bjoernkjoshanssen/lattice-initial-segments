module
public import LatticeInitialSegments.Feedback

/-! Instantiate the two-writer run with the actual convergence monitor.
The witness uses the parent's root and a finite computation on its image.
No bound on the discovery stage of the encoded witness is assumed. -/
@[expose] public section
namespace LIS.Full.Machine.Feedback
open Encodable Nat.Partrec.Code
set_option synthInstance.maxSize 2048

variable {L : Type} [Lattice L] [BoundedOrder L] [Finite L] [Nontrivial L]
  {d : ℕ} {P : Code.Presentation L d} {w : Word} {e v : ℕ} {c base : Program}

def query (e : ℕ) : Query.Convergence := ((e,[]),([],0),0)
def question (base c : Program) (e : ℕ) : Question :=
  ((base,[growing 0]),false,c,encode (query e))

private theorem answer (r : Reader) (t : ℕ) :
    supply r t (some (question base c e)) =
      Query.reply Query.Answer c (r (base,[growing 0]),t,query e) :=
  Query.reply_encoded _ _ _ _

private theorem missing (ok : Query.Accepts c (Query.convergence P)) (t : ℕ) :
    supply (view [[],[]] t) t (some (question base c e)) = none := by
  rw [answer]
  have empty : view [[],[]] t (base,[growing 0]) = [] := by
    change composeRows (Fixed.rows base t) [] = []
    simp [composeRows,depth]
  rw [empty]
  cases h : Query.reply Query.Answer c ([],t,query e) with
  | none => rfl
  | some i =>
    obtain ⟨l,a,pre,⟨_,_,bound,_⟩,_⟩ := ok.reply_sound h
    exact False.elim (Nat.not_lt_zero _ (bound.trans_le pre.length_le))

private theorem visible (idcode : Index base (Fixed.table (Tree.ident (product P))))
    (legal : (product P).Legal w) (p : Publication) (written : p.rows 0 6 = root w) :
    (p.parent (base,[growing 0])).Maps [] w := by
  obtain ⟨s,le,h,eq⟩ := (Fixed.maps idcode legal).later 6
  have pre : root w <+: p.rows 0 s := written ▸ p.rows_prefix 0 le
  let outer := (Fixed.stream base).rows s
  have ext := composeRows_prefix (List.prefix_refl outer) pre
  have nil : (product P).Legal [] := (product P).zero_mem 0
  have fit : ([] : Word).length < (composeRows outer (root w)).length :=
    ((root_good legal).available_at nil).mpr ⟨Nat.zero_lt_one,h⟩
  refine ⟨s,fit.trans_le ext.length_le,?_⟩
  exact (read_prefix ext [] fit).symm.trans (((root_good legal).read_comp fit nil).trans eq)

/-- Every finite computation at the new root gives an actual correction
on the permanent history, followed by publication of the child's root. -/
theorem convergence (ok : Query.Accepts c (Query.convergence P))
    (idcode : Index base (Fixed.table (Tree.ident (product P))))
    (legal : (product P).Legal w) (ev : (FiniteUse.numbered e).eval (0,w) = some v) :
    Returns (question base c e) (root w) := by
  apply feedback (missing ok)
  intro p written
  let a := p.parent (base,[growing 0])
  obtain ⟨s,h,eq⟩ := visible idcode legal p written
  have found : Query.Found (Query.convergence P) a.rows (query e) := by
    refine ⟨s,a.rows s,([],v,[]),List.prefix_refl _,?_,List.nil_prefix,h,?_⟩
    · exact Tail.of_legal (P := P) (x := []) ((product P).zero_mem 0) le_rfl
    · change (FiniteUse.numbered e).eval (0,read (a.rows s) []) = some v
      rw [show read (a.rows s) [] = w from eq,ev]
  rcases ok.reply_stable a.inc (query e) with ⟨no,_⟩ | ⟨t,l,y,_,_,yes⟩
  · exact False.elim (no found)
  · refine ⟨t,?_⟩
    rw [answer]
    exact Option.isSome_iff_exists.mpr ⟨_,yes t le_rfl⟩

/-- The test runs on every finite presentation. For a constant program,
choose a clock whose trial uses zero letters and a legal word long enough
to reach that trial. -/
theorem example_run (P : Code.Presentation L d) :
    ∃ base c e w, Index base (Fixed.table (Tree.ident (product P))) ∧
      Query.Accepts c (Query.convergence P) ∧ (product P).Legal w ∧
      Returns (question base c e) (root w) := by
  obtain ⟨base,idcode⟩ := Fixed.exists_code (Tree.ident (product P))
  obtain ⟨c,ok,_⟩ := Query.convergence_monitor P
  obtain ⟨f,hf⟩ := index_exists (show Computable (fun _ : ℕ × Word => (0 : ℕ)) from .const 0)
  obtain ⟨k,hk⟩ := evaln_complete.mp (Part.eq_some_iff.mp (hf (0,[])))
  let s := Nat.pair 0 (k+1)
  have big : k+1 ≤ s := Nat.right_le_pair _ _
  let z := initial (fun _ => 0) (s+1)
  have legal : (product P).Legal z := (product P).legal_of_mem ((product P).zero_mem (s+1))
  have step : FiniteUse.trial (encode f,0,z) s = some (encode (0 : ℕ)) := by
    simp only [FiniteUse.trial,show 0 < s by omega,↓reduceIte,Denumerable.ofNat_encode]
    rw [show s.unpair.1 = 0 by simp [s],List.take_zero]
    exact evaln_mono (Nat.le_of_succ_le big) hk
  obtain ⟨v,hv⟩ := FiniteUse.success (n := z.length) step (by simp [z])
  exact ⟨base,c,encode f,z,idcode,ok,legal,convergence ok idcode legal (e := encode f) (v := v) hv⟩

end LIS.Full.Machine.Feedback
