module
public import LatticeInitialSegments.Trees

/-! Transfer of projections (Lemma 3.5). Each direction uses a finite
lookup table. The selected row need not be the row of the true branch. -/
@[expose] public section
namespace LIS
open scoped Computability

abbrev Rows := List (Word × Word)

def lookup (w : Word) (rows : Rows) : Word :=
  rows.foldr (fun row rest => if w = row.1 then row.2 else rest) []

theorem lookup_pr : Primrec₂ lookup :=
  Primrec.list_foldr (h := fun (z : Word × Rows) (p : (Word × Word) × Word) => if z.1 = p.1.1 then p.1.2 else p.2)
    Primrec.snd (.const [])
    (Primrec.ite (Primrec.eq.comp (Primrec.fst.comp Primrec.fst)
      (Primrec.fst.comp (Primrec.fst.comp Primrec.snd)))
      (Primrec.snd.comp (Primrec.fst.comp Primrec.snd)) (Primrec.snd.comp Primrec.snd))

theorem lookup_eq {xs : List Word} {x : Word} (hx : x ∈ xs)
    {key value : Word → Word}
    (h : ∀ y ∈ xs, key x = key y → value x = value y) :
    lookup (key x) (xs.map fun y => (key y,value y)) = value x := by
  induction xs with
  | nil => simp at hx
  | cons y ys ih =>
    by_cases e : key x = key y
    · simp only [lookup,List.map_cons,List.foldr_cons,e,↓reduceIte]
      exact (h y List.mem_cons_self e).symm
    · simp only [lookup,List.map_cons,List.foldr_cons,e,↓reduceIte]
      apply ih
      · exact (List.mem_cons.mp hx).resolve_left (fun eq => e (congrArg key eq))
      · exact fun z hz => h z (List.mem_cons_of_mem _ hz)

/-- Read coordinate n from a level-(n+1) lookup. -/
def decodeLevel (levels : ℕ → List Word) (key value : Word → Word) (n : ℕ) (w : Word) :=
  (lookup w ((levels (n+1)).map fun y => (key y,value y))).getD n 0

def decoder {levels : ℕ → List Word} {key value : Word → Word} {use : ℕ → ℕ}
    (hl : Computable levels) (hk : Computable key) (hv : Computable value)
    (hu : Computable use) : Decoder where
  use := use
  read := decodeLevel levels key value
  use_comp := hu
  read_comp := (Primrec.list_getD 0).to_comp.comp
    (lookup_pr.to_comp.comp Computable.snd
      ((map_computable (hk.pair hv)).comp (hl.comp (Computable.succ.comp Computable.fst))))
    Computable.fst

namespace Tree
variable {L M : Type} [Lattice L] [BoundedOrder L] [Lattice M] [BoundedOrder M]
  {S : Space M} {D : Space L} {φ : Map L M} (T : Tree S D φ) (k : L)

noncomputable def forward : Decoder :=
  decoder S.level_comp (S.project_comp (φ.toFun k))
    ((D.project_comp k).comp T.computable) Computable.succ

noncomputable def backward : Decoder :=
  decoder S.level_comp ((D.project_comp k).comp T.computable)
    (S.project_comp (φ.toFun k)) (T.height_comp.comp Computable.succ)

theorem forward_spec {X : RealSeq} (h : S.Path X) :
    (T.forward k).computes (S.tab.proj (φ.toFun k) X) (D.tab.proj k (T.image X)) := by
  intro n
  change decodeLevel S.level (S.tab.project _) (fun y => D.tab.project k (T.node y)) n
    (initial _ (n+1)) = _
  rw [← S.tab.project_initial]
  unfold decodeLevel
  rw [lookup_eq (S.mem_level h _) (key := S.tab.project (φ.toFun k))
    (value := fun y => D.tab.project k (T.node y))
    (fun y hy => (T.transfer k (S.mem_level h _) hy).mpr)]
  rw [← T.image_initial h,D.tab.project_initial,initial_get _ (T.growth _)]

theorem backward_spec {X : RealSeq} (h : S.Path X) :
    (T.backward k).computes (D.tab.proj k (T.image X)) (S.tab.proj (φ.toFun k) X) := by
  intro n
  change decodeLevel S.level (fun y => D.tab.project k (T.node y))
    (S.tab.project _) n (initial _ (T.height (n+1))) = _
  rw [← D.tab.project_initial,T.image_initial h]
  unfold decodeLevel
  rw [lookup_eq (S.mem_level h _) (key := fun y => D.tab.project k (T.node y))
    (value := S.tab.project (φ.toFun k))
    (fun y hy => (T.transfer k (S.mem_level h _) hy).mp)]
  rw [S.tab.project_initial,initial_get _ (Nat.lt_succ_self n)]

/-- Both reductions work for every branch through the source tree. -/
theorem projection_equiv {X : RealSeq} (h : S.Path X) :
    oracle (D.tab.proj k (T.image X)) ≡ᵀ oracle (S.tab.proj (φ.toFun k) X) :=
  ⟨Decoder.reduces (T.forward_spec k h), Decoder.reduces (T.backward_spec k h)⟩

theorem image_equiv {X : RealSeq} (h : S.Path X) : oracle (T.image X) ≡ᵀ oracle X := by
  have top (A : Type) [Lattice A] [BoundedOrder A] (U : Table A ℕ) (Y : RealSeq) :
      U.proj ⊤ Y = Y := funext fun _ => U.rep_top _
  simpa only [φ.one,top] using T.projection_equiv ⊤ h

end Tree
end LIS
