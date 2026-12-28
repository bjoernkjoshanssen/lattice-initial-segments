module
public import LatticeInitialSegments.RowMachine

/-! Verification of the whole-level loop. The program operates on lists of
rows. Trial trees and their laws are used only in the correctness proof. -/
@[expose] public section
namespace LIS.Full.Dialogue
variable {L : Type} [Lattice L] [BoundedOrder L] [Finite L] [Nontrivial L]
  {d : ℕ} {P : Code.Presentation L d} {o p : Word} {k : L} {H : ℕ}

theorem Drives.post {A : Type} {C : Evidence → Prop} {R S : Evidence → A → Prop}
    {f : Play L A} {n : ℕ} (h : Drives P o k R f n C)
    (ok : ∀ E a, C E → R E a → S E a) : Drives P o k S f n C := by
  induction h with
  | done a out ha => exact .done a out fun E e => ok E a e (ha E e)
  | wait out no => exact .wait out no
  | impossible no => exact .impossible no
  | split s l out p hs lt room _ ih =>
    exact .split s l out p hs lt room fun u v z a b x y hu hv eq ne =>
      ih u v z a b x y hu hv eq ne fun E w e => ok E w e.1
  | converge s h z out p hs le room _ ih =>
    exact .converge s h z out p hs le room fun u a x hu =>
      ih u a x hu fun E w e => ok E w e.1

noncomputable def table (A : Trial P H) : Rows :=
  ((product P).level H).map fun x => (x,A.node x)

theorem lookup_table (A : Trial P H) {x : Word} (hx : x ∈ (product P).level H) :
    lookup x (table A) = A.node x :=
  lookup_eq (key := id) (value := A.node) hx fun _ _ e => congrArg A.node e

theorem update_table (A : Trial P H) (B : Trial P H) {j : ℕ} {b : Patch} (le : j < H)
    (h : ∀ x, B.node x = A.node x ++ applyPatch b (Trial.letter P j x).val) :
    update (table A) j b = table B := by
  unfold update table
  rw [List.map_map]
  apply List.map_congr_left
  intro x hx
  simp only [Function.comp_apply,h,Trial.letter_eq hx le]

def Complete (A : Trial P H) (us : List Task) (E : Evidence) (r : Rows) :=
  ∃ B, A.Extends B ∧ r = table B ∧ ∀ u ∈ us, Trial.Split E u.1 B

theorem loop_drives {F : Choices L} (ok : F.Correct P)
    (A : Trial P H) (above : A.Above p o)
    (us : List Task) (valid : ∀ u ∈ us, ValidTask P H p k u) :
    Drives P o k (Complete A us) (loop F.run k us (table A)) (7 * us.length) (fun _ => True) := by
  induction us generalizing A with
  | nil =>
    simp only [List.length_nil,Nat.mul_zero]
    exact .done _ rfl fun _ _ => ⟨A,A.refl,rfl,by simp⟩
  | cons u us ih =>
    obtain ⟨⟨hx,hy,px,py,_⟩,hj,diff⟩ := valid u List.mem_cons_self
    let a := Trial.letter P u.2 u.1.1
    let b := Trial.letter P u.2 u.1.2
    have ne : ¬ P.unionTable.rel k a.val b.val := by
      simpa only [a,b,Trial.letter_eq hx hj,Trial.letter_eq hy hj] using diff
    have room : u.2+2 ≤ (A.node u.1.1).length := by
      rw [A.len hx]
      exact le_trans (Nat.add_le_add_right hj.le _) A.slack
    have pair := ok.run (A.legal hx) (A.legal hy) (above hx px) (above hy py)
      ((A.len hy).trans (A.len hx).symm) room a b ne
    have job_eq : job k (table A) u =
        (k,(A.node u.1.1,A.node u.1.2),u.2,a.val,b.val) := by
      simp only [job,lookup_table A hx,lookup_table A hy,a,b,Trial.letter_eq hx hj,
        Trial.letter_eq hy hj]
    rw [loop_cons,job_eq,List.length_cons,Nat.mul_succ]
    apply Drives.chain pair
    intro patch
    by_cases good : P.Prolongs (product P) u.2 (A.node u.1.1).length
        (fun i => applyPatch patch i.val)
    · rw [A.len hx] at good
      obtain ⟨B,ext,e⟩ := A.append hj good
      rw [update_table A B hj e]
      have rest := ih B (above.extend ext) (fun v hv => valid v (List.mem_cons_of_mem _ hv))
      apply (rest.weaken (fun _ h => h.1)).post
      rintro E r ⟨_,_,hit⟩ ⟨D,g,rfl,tail⟩
      refine ⟨D,ext.trans g,rfl,?_⟩
      intro v hv
      rcases List.mem_cons.mp hv with rfl | old
      · have split : Trial.Split E v.1 B := by
          unfold Trial.Split
          rw [e,e]
          exact hit
        exact Evidence.Clash.extend split (g hx) (g hy)
      · exact tail v old
    · exact .impossible fun _ h => good h.2.1

def Finished (A : Trial P H) (p : Word) (k : L) (E : Evidence) (r : Rows) :=
  ∃ B, A.Extends B ∧ r = table B ∧ Trial.Separated p k E B

theorem level_drives {F : Choices L} (ok : F.Correct P)
    (A : Trial P H) (above : A.Above p o) (k : L) :
    Drives P o k (Finished A p k) (loop F.run k (tasks P H p k) (table A))
      (7 * (tasks P H p k).length) (fun _ => True) := by
  apply (loop_drives ok A above _ (fun _ => valid_of_mem)).post
  rintro E r _ ⟨B,ext,e,sep⟩
  refine ⟨B,ext,e,?_⟩
  intro x y hx hy px py ne
  obtain ⟨j,hj⟩ := mem_tasks (x := x) (y := y) (k := k) (p := p) ⟨hx,hy,px,py,ne⟩
  exact sep ((x,y),j) hj

end LIS.Full.Dialogue
