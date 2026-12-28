module
public import LatticeInitialSegments.PairProgram

/-! Verification of the replay controller. The specification quantifies over
all witnesses the monitor could supply, including nonminimal ones and answers
obtained from different snapshots. -/
@[expose] public section
namespace LIS.Full.Dialogue

variable {L : Type} [Lattice L] [BoundedOrder L] [Finite L] [Nontrivial L]
  {d : ℕ} (P : Code.Presentation L d)

def Separates (s t : Word) {j : ℕ} (p q : P.Letter j) (E : Evidence) (b : Patch) :=
  SeparatesPair s t p q E (fun a => applyPatch b a.val)

namespace Choices
variable {P} {F : Choices L} {o s t : Word} {k m : L} {j : ℕ}

theorem Correct.transport (ok : F.Correct P)
    (hs : (product P).Legal s) (ht : (product P).Legal t)
    (ps : o <+: s) (pt : o <+: t) (len : t.length = s.length) (room : j+1 ≤ s.length)
    (p q : P.Letter j) (greatest : ∀ l, P.unionTable.rel l p.val q.val ↔ l ≤ m)
    {x y : Word} (hx : Tail P s.length 1 x) (hy : Tail P s.length 1 y)
    (eq : P.unionTable.project m x = P.unionTable.project m y) {z a b : ℕ} (ne : a ≠ b) :
    Drives P o k (Separates P s t p q)
      (F.transport ((s,t),j,p.val,q.val) (z,(x,a),y,b)) 3
      (fun E => E.holds (s ++ x) z a ∧ E.holds (s ++ y) z b) := by
  have ready : HomReady P (s,(j,p.val,q.val),x,y) := by
    refine ⟨room,p.isLt,q.isLt,hx,hy,?_⟩
    intro l h
    obtain ⟨bnd,rel⟩ := (P.unionTable.project_eq _ _ _).mp eq
    exact (P.unionTable.project_eq _ _ _).mpr
      ⟨bnd,fun i hi => P.unionTable.antitone ((greatest l).mp h) (rel i hi)⟩
  have joins := ok.hom _ ready
  simp only [Choices.transport,homInput]
  generalize F.hom (s,(j,p.val,q.val),x,y) = maps at joins ⊢
  obtain ⟨f,g,h⟩ := maps
  simp only [Joins] at joins
  obtain ⟨ff,gg,hh,u,v,w,r⟩ := joins
  have hf := ff.block
  have hg := gg.block
  have hc : P.Block j (fun i => s.length + i) x.length (fun _ => y) :=
    ⟨fun _ => by rw [← r]; exact hh.block.1 q,fun _ _ _ _ => rfl⟩
  have l₁ : (product P).Legal (t ++ entry f q.val) := by
    apply Tail.legal ht (h := 0)
    rw [len]
    exact (hf.1 q).2
  have l₂ := Tail.legal hs (h := 0) (x := entry g p.val) (P := P) (hg.1 p).2
  have l₃ : (product P).Legal (t ++ y) := by
    apply Tail.legal ht (h := 0)
    rw [len]
    exact (hc.1 q).2
  simp only [vertices]
  apply drives_middle (n := 0) (m := s.length + x.length) z (by decide : 0 ≤ 1) (Nat.zero_le _)
    l₁ l₂ l₃ (pt.trans (List.prefix_append _ _)) (ps.trans (List.prefix_append _ _))
    (pt.trans (List.prefix_append _ _)) (by simp [len,(hf.1 q).1]) (by simp [(hg.1 p).1])
    (by simp [len,(hc.1 q).1])
  intro ν i l c hν
  by_cases fst : a ≠ i
  · apply Drives.done (f,ν) (by simp [select,fst])
    rintro E ⟨⟨ax,_⟩,b₁,_,_⟩
    refine ⟨prolong hf hν,z,a,i,?_,?_,fst⟩
    · simp only [applyPatch,← List.append_assoc,u]
      exact E.mono (List.prefix_append _ _) ax
    · simpa only [applyPatch,List.append_assoc] using b₁
  by_cases snd : l ≠ i
  · apply Drives.done (g,ν) (by simp [select,fst,snd])
    rintro E ⟨_,b₁,b₂,_⟩
    refine ⟨prolong hg hν,z,l,i,?_,?_,snd⟩
    · simpa only [applyPatch,List.append_assoc] using b₂
    · simpa only [applyPatch,List.append_assoc,v] using b₁
  by_cases third : l ≠ c
  · apply Drives.done (h,ν) (by simp [select,fst,snd,third])
    rintro E ⟨_,_,b₂,b₃⟩
    refine ⟨prolong hh.block hν,z,l,c,?_,?_,third⟩
    · simpa only [applyPatch,List.append_assoc,w] using b₂
    · simpa only [applyPatch,List.append_assoc,r] using b₃
  · have last : b ≠ c := by omega
    apply Drives.done ([],y ++ ν) (by simp [select,fst,snd,third])
    rintro E ⟨⟨_,ay⟩,_,_,b₃⟩
    have const (a : ℕ) : applyPatch ([],y ++ ν) a = y ++ ν := by simp [applyPatch,entry,List.getD]
    unfold Separates SeparatesPair
    simp only [const]
    refine ⟨prolong hc hν,z,b,c,?_,?_,last⟩
    · rw [← List.append_assoc]
      exact E.mono (List.prefix_append _ _) ay
    · rwa [← List.append_assoc]

theorem Correct.run (ok : F.Correct P) (hs : (product P).Legal s) (ht : (product P).Legal t)
    (ps : o <+: s) (pt : o <+: t) (len : t.length = s.length)
    (room : j+2 ≤ s.length) (p q : P.Letter j) (diff : ¬ P.unionTable.rel k p.val q.val) :
    Drives P o k (Separates P s t p q)
      (F.run (k,(s,t),j,p.val,q.val)) 7 (fun _ => True) := by
  let m := F.label (p.val,q.val)
  have greatest : ∀ l, P.unionTable.rel l p.val q.val ↔ l ≤ m := ok.label _ _
  have drop : k ⊓ m < k :=
    lt_of_le_not_ge inf_le_left (fun e => diff ((greatest k).mpr (le_trans e inf_le_right)))
  simp only [Choices.run]
  apply Drives.split s (k ⊓ m) (ask_nil _ _) ps hs drop (by omega)
  intro u v z a b i₀ j₀ hu hv same ne
  have ready : MeetReady P ((k,m),s,u,v) := ⟨by dsimp; omega,hu,hv,same⟩
  have meets := ok.meet _ ready
  simp only [ask_cons,Choices.interpolate,meetInput]
  unfold m at meets
  generalize F.meet ((k,F.label (p.val,q.val)),s,u,v) = B at meets ⊢
  obtain ⟨x,y,w⟩ := B
  simp only [Meets] at meets
  obtain ⟨hx,hy,hw,e₁,e₂,e₃,e₄⟩ := meets
  have lx := ((P.unionTable.project_eq _ _ _).mp e₁).1.symm
  have ly := ((P.unionTable.project_eq _ _ _).mp e₂).1.symm.trans lx
  have lw := ((P.unionTable.project_eq _ _ _).mp e₃).1.symm.trans ly
  have lv := ((P.unionTable.project_eq _ _ _).mp e₄).1.symm.trans lw
  apply drives_middle (n := 3) (m := s.length + u.length) z (le_refl 1) (by omega)
    (Tail.legal hs hx) (Tail.legal hs hy) (Tail.legal hs hw)
    (ps.trans (List.prefix_append _ _)) (ps.trans (List.prefix_append _ _))
    (ps.trans (List.prefix_append _ _)) (by simp [lx]) (by simp [ly]) (by simp [lw])
  intro ν i j' l hν
  have gu := (hu.relax (by decide : 1 ≤ 2)).append hν
  have gv := (hv.relax (by decide : 1 ≤ 2)).append (by rwa [lv])
  have gx := hx.append (by rwa [lx])
  have gy := hy.append (by rwa [ly])
  have gw := hw.append (by rwa [lw])
  by_cases agree : a = i ∧ j' = l
  · simp only [Choices.resume,consistent,agree]
    obtain ⟨rfl,rfl⟩ := agree
    by_cases left : a ≠ j'
    · simp only [link,ite_eq_left left]
      apply (ok.transport (k := k) hs ht ps pt len (by omega) p q greatest
        gx gy (append_project e₂ ν) (z := z) left).weaken
      rintro E ⟨_,xx,yy,_⟩
      rw [List.append_assoc] at xx yy
      exact ⟨xx,yy⟩
    · simp only [link,ite_eq_right left]
      obtain rfl := not_not.mp left
      apply (ok.transport (k := k) hs ht ps pt len (by omega) p q greatest
        gw gv (append_project e₄ ν) (z := z) ne).weaken
      rintro E ⟨⟨_,_,g⟩,_,_,ww⟩
      have h := E.mono (List.prefix_append _ ν) g
      rw [List.append_assoc] at h ww
      exact ⟨ww,h⟩
  · apply Drives.wait (by simp [Choices.resume,consistent,agree])
    rintro E ⟨⟨_,f,_⟩,xx,yy,ww⟩ r
    have h := E.mono (List.prefix_append _ ν) f
    rw [List.append_assoc] at h xx yy ww
    exact agree ⟨r.equal hs ps gu gx (append_project e₁ ν) h xx,
      r.equal hs ps gy gw (append_project e₃ ν) yy ww⟩

end Choices

/-- A single computable strategy for all pairs in this presentation.
The controller has no argument for the evidence relation or the parent. -/
theorem pair_controller [Primcodable L] [Inhabited L] :
    ∃ f : Job L → Play L Patch, Computable₂ f ∧
      ∀ ⦃o s t : Word⦄ ⦃k : L⦄ ⦃j : ℕ⦄, (product P).Legal s → (product P).Legal t →
        o <+: s → o <+: t → t.length = s.length → j+2 ≤ s.length →
        ∀ p q : P.Letter j, ¬ P.unionTable.rel k p.val q.val →
          Drives P o k (Separates P s t p q) (f (k,(s,t),j,p.val,q.val)) 7 (fun _ => True) := by
  obtain ⟨F,h,c⟩ := Choices.exists_effective P
  exact ⟨F.run,h.run,fun _ _ _ _ _ => c.run⟩

end LIS.Full.Dialogue
