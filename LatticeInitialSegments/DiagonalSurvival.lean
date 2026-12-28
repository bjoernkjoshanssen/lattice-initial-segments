module
public import LatticeInitialSegments.DiagonalRoute

/-! Identify the monitored factor on the true path. Both its
intermediate images and the committed source prefix are recovered
from the same permanent publications. -/
@[expose] public section
namespace LIS.Full.Splitting.Priority.Diag
open Guess Machine Cover Encodable
set_option synthInstance.maxSize 4096

variable {C : Routes} {R : Test} {p : Policy} {hp : Computable₂ p} {M : Engine}
  {c : Program} {e t u s : ℕ} {w v : Entries} {x : Word} {b q : Bool}

variable {T : Diagram.Trace R hp} {i k : ℕ} {r : Route}

def route (C : Routes) (o : Node) (f : Chain) (i : ℕ) :=
  piece C (o.take i) (f.take ((o.length - i) * 2))

theorem route_pr (C : Routes) :
    Primrec (fun z : Node × Chain × ℕ => route C z.1 z.2.1 z.2.2) := by
  have i : Primrec (fun z : Node × Chain × ℕ => z.2.2) := .comp .snd .snd
  have n := Primrec.nat_sub.comp (Primrec.list_length.comp .fst) i
  exact (piece_pr C).comp (Primrec.list_take.comp i .fst) (Primrec.list_take.comp
    (Primrec.nat_mul.comp n (.const 2)) (.comp .fst .snd))

noncomputable def monitor (C : Routes) (hp : Computable₂ p) (w : Entries) (i : ℕ) :=
  (publication hp).parent (route C (bits w) (chain C w) i)

theorem connected (valid : Valid C hp w)
    (ready : Ready hp t (chain C w) (bits w) x) (i : ℕ) :
    Links (publication hp) ((bits w).take i) (bits w) (C.route (chain C (w.take i)))
      (C.route (chain C w)) (route C (bits w) (chain C w) i) := by
  obtain ⟨y,base,_⟩ := valid.focus (List.take_prefix i w) ready
  rw [show bits (w.take i) = (bits w).take i by simp [bits,List.map_take]] at base
  apply links C ready base
  rw [← valid.trim i,List.take_append_drop]

theorem earlier (D : Rounds C R hp) (fixed : Ranked.Fixed D.entries s)
    (le : i ≤ (D.entries s).length) :
    C.route (chain C ((D.entries s).take i)) = D.toTrace.survivor i := by
  obtain ⟨k,h⟩ := D.toTrace.stable i
  let u := max s k
  have pre := (List.take_prefix i _).trans (fixed u (le_max_left _ _))
  have eq := ((D.valid u).suffix pre).2.2
  rw [List.length_take,min_eq_left le] at eq
  exact eq.symm.trans (h u (le_max_right _ _)).2.2

theorem Links.recover (P : Diagram.Paths T)
    (link : Links (publication hp) (path R i) (path R k) (T.survivor i) (T.survivor k) r) :
    let m := (publication hp).parent r
    m.Unbounded ∧ ∃ (h : path R i <+: path R k)
      (Q : Tree (Switch.space (path R k)) (Switch.space (path R i)) (Stage.transition h)),
      m.Reads Q ∧ Q.image (P.source k) = P.source i := by
  intro m
  obtain ⟨sub,laws,via⟩ := link
  obtain ⟨surv,_,good⟩ := T.survives k
  have rows := surv.growth.unbounded good
  have mapped (x : Word) (hx : (Switch.space (path R k)).Legal x) :
      ∃ z, m.Maps x z ∧ ((publication hp).parent (T.survivor i)).Maps z ((P.tree k).node x) := by
    obtain ⟨t,lt⟩ := rows x.length
    exact via hx ⟨t,lt,(P.reads k t x lt).symm⟩
  have all : m.Unbounded := by
    intro n
    obtain ⟨_,⟨t,lt,_⟩,_⟩ := mapped _ ((Switch.space _).legal_of_mem ((Switch.space _).zero_mem n))
    exact ⟨t,by simpa using lt⟩
  obtain ⟨Q,read⟩ := RowLog.tree all laws
  refine ⟨all,sub,Q,read,?_⟩
  apply (P.tree i).image_inj (Q.image_path (P.legal k)) (P.legal i)
  rw [← (P.tree i).comp_image Q (P.legal k),P.image,← P.image k]
  funext j
  obtain ⟨z,inner,outer⟩ := mapped _ ((Switch.space _).legal_of_mem
    ((Switch.space _).mem_level (P.legal k) (j+1)))
  change ((P.tree i).node (Q.node (LIS.initial (P.source k) (j+1)))).getD j 0 = _
  rw [inner.reads read,outer.reads (P.reads i)]
  rfl

theorem through (P : Diagram.Paths T) (pos : Position hp t (chain C w) (bits w) x)
    (eq : bits w = path R k) (rt : C.route (chain C w) = T.survivor k)
    (big : 0 < (out p t).length) : LIS.initial (P.source k) x.length = x := by
  have hx := pos.ready.legal
  have seen := pos.maps C
  rw [eq] at hx
  rw [rt] at seen
  apply (P.tree k).injective_on ((Switch.space _).legal_of_mem
    ((Switch.space _).mem_level (P.legal k) _)) hx
  rw [← (P.tree k).image_initial (P.legal k),P.image,← (P.tree k).height_eq hx,
    seen.reads (P.reads k)]
  exact P.follows _ (pos.kept big)

end LIS.Full.Splitting.Priority.Diag
