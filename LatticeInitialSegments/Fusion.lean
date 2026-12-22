module
public import LatticeInitialSegments.Settled

/-! The limiting real and the compatible branches in (4.1). -/
@[expose] public section
namespace LIS
namespace Tree
variable {L M : Type} [Lattice L] [BoundedOrder L] [Lattice M] [BoundedOrder M]
  {S : Space L} {D : Space M} {φ : Map M L} (T : Tree S D φ)

theorem height_mono : Monotone T.height := fun m n h =>
  ((T.order (S.zero_mem m) (S.zero_mem n)).mpr (initial_prefix _ h)).length_le

theorem image_inj {X Y : RealSeq} (hx : S.Path X) (hy : S.Path Y)
    (eq : T.image X = T.image Y) : X = Y := by
  funext i
  have g := T.injective_on (S.legal_of_mem (S.mem_level hx (i+1)))
    (S.legal_of_mem (S.mem_level hy (i+1))) (by rw [← T.image_initial hx,← T.image_initial hy,eq])
  simpa only [initial_get _ (Nat.lt_succ_self i)] using congrArg (fun w : Word => w.getD i 0) g

theorem closed {Y : RealSeq}
    (approx : ∀ m, ∃ w, S.Legal w ∧ m < (T.node w).length ∧
      initial Y (T.node w).length = T.node w) : T.Branch Y := by
  have exactLevel (n : ℕ) : ∃ v ∈ S.level n, T.node v = initial Y (T.height n) := by
    obtain ⟨w,hw,lt,e⟩ := approx (T.height n)
    have le : n ≤ w.length := by
      by_contra bad
      rw [T.height_eq hw] at lt
      exact (not_lt_of_ge (T.height_mono (le_of_not_ge bad))) lt
    obtain ⟨v,hv,f⟩ := S.ancestor hw le
    have a := (T.order hv hw).mpr f
    have b := initial_prefix Y lt.le
    rw [e] at b
    refine ⟨v,hv,?_⟩
    rcases List.prefix_or_prefix_of_prefix a b with g|g
    · exact g.eq_of_length (by rw [initial_length,T.height_eq hv])
    · exact (g.eq_of_length (by rw [initial_length,T.height_eq hv])).symm
  choose v hv eq using exactLevel
  have mono {n m : ℕ} (h : n ≤ m) : v n <+: v m := by
    apply (T.order (hv n) (hv m)).mp
    rw [eq,eq]
    exact initial_prefix _ (T.height_mono h)
  let X := fun i => (v (i+1)).getD i 0
  have hx : S.Path X := fun i => S.legal (hv (i+1)) i (Nat.lt_succ_self _)
  have init (n : ℕ) : initial X n = v n := by
    apply List.ext_getElem (by rw [initial_length,S.length_of_mem (hv n)])
    intro i hi hj
    rw [initial_length] at hi
    have b : i < (v (i+1)).length := by rw [S.length_of_mem (hv _)]; omega
    simp only [initial,List.getElem_map,List.getElem_range,X]
    rw [prefix_get (mono (show i+1 ≤ n from hi)) b,List.getD_eq_getElem?_getD,
      List.getElem?_eq_getElem hj,Option.getD_some]
  refine ⟨X,hx,?_⟩
  funext i
  have g := T.image_initial hx (i+1)
  rw [init,eq] at g
  simpa only [initial_get _ (T.growth (i+1))] using congrArg (fun w : Word => w.getD i 0) g

end Tree

namespace Guess
namespace Condition
variable {E F : Condition}

theorem factor (h : E.Refines F) {X Y : RealSeq} (hx : E.src.Path X) (hy : F.src.Path Y)
    (eq : E.tree.image X = F.tree.image Y) :
    ∃ (p : E.o <+: F.o) (Q : Tree F.src E.src (Stage.transition p)), Q.image Y = X := by
  obtain ⟨p,Q,g⟩ := h
  refine ⟨p,Q,E.tree.image_inj (Q.image_path hy) hx ?_⟩
  rw [← E.tree.comp_image Q hy,eq]
  funext j
  simp only [Tree.image,g]
  rfl

end Condition

namespace Trace
variable {R : Test} {req : Requirement} (H : Trace R req)

noncomputable def g : RealSeq := fun n => (H.word (H.last n+1)).getD n 0

theorem initial_g (s : ℕ) : initial H.g (H.word s).length = H.word s := by
  apply List.ext_getElem (by simp)
  intro i _ hi
  have e : H.g i = (H.word s).getD i 0 := by
    rcases le_total (H.last i+1) s with le|le
    · exact prefix_get (H.lemma42 le) (H.unbounded i)
    · exact (prefix_get (H.lemma42 le) hi).symm
  simp only [initial,List.getElem_map,List.getElem_range,e,List.getD_eq_getElem?_getD,
    List.getElem?_eq_getElem hi,Option.getD_some]

theorem branch {E : Condition} {s : ℕ} (h : ∀ t ≥ s, E.Refines (H.state t).current) :
    E.tree.Branch H.g := by
  apply Tree.closed
  intro m
  let t := max s (H.last m+1)
  obtain ⟨x,⟨hx,e⟩,_⟩ := (h t (le_max_left _ _)).preimage
  change E.tree.node x = H.word t at e
  refine ⟨x,hx,?_⟩
  rw [e]
  exact ⟨(H.unbounded m).trans_le (H.lemma42 (le_max_right _ _)).length_le,H.initial_g t⟩

theorem final_branch (n : ℕ) : (H.final n).tree.Branch H.g :=
  H.branch (s := H.time n) fun _ le => (H.future (H.final_bits n) le).1

noncomputable def G (n : ℕ) := (H.final_branch n).choose

theorem path_G (n : ℕ) : (H.final n).src.Path (H.G n) := (H.final_branch n).choose_spec.1

theorem image_G (n : ℕ) : (H.final n).tree.image (H.G n) = H.g :=
  (H.final_branch n).choose_spec.2

theorem G_zero : H.G 0 = H.g := by
  have eq : H.final 0 = Condition.start := by rw [final,time,H.init]; rfl
  have e := H.image_G 0
  rw [eq] at e
  exact (Tree.ident_image (D := base) (H.G 0)).symm.trans e

theorem factor_G {n m : ℕ} (le : n ≤ m) :
    ∃ (p : (H.final n).o <+: (H.final m).o)
      (Q : Tree (H.final m).src (H.final n).src (Stage.transition p)),
      Q.image (H.G m) = H.G n :=
  Condition.factor (H.coherent le) (H.path_G n) (H.path_G m)
    ((H.image_G n).trans (H.image_G m).symm)

end Trace
end Guess
end LIS
