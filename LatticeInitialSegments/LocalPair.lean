module
public import LatticeInitialSegments.LocalQueries

/-! Separate a prescribed pair or interrupt inside the current cone.
The split question uses delay two. The meet and homogeneity chains each
use three convergence questions and consume one unit of delay. -/
@[expose] public section
namespace LIS.Full
variable {L : Type} [Lattice L] [BoundedOrder L] [Finite L] [Nontrivial L]
  {d : ℕ} (P : Code.Presentation L d)

local notation "πₗ" => P.unionTable.project

/-- A pair of delayed suffixes, with the numerical answers on a common input. -/
structure Edge (s : Word) (m : L) where
  x : Word
  y : Word
  input : ℕ
  left : ℕ
  right : ℕ
  legalX : Tail P s.length 1 x
  legalY : Tail P s.length 1 y
  same : πₗ m x = πₗ m y
  diff : left ≠ right

variable {P} {o s t : Word} {k m : L}

def Edge.seen (E : Evidence) (e : Edge P s m) :=
  E.holds (s ++ e.x) e.input e.left ∧ E.holds (s ++ e.y) e.input e.right

private theorem append_project {x y : Word} (e : P.unionTable.project k x =
    P.unionTable.project k y) (v : Word) :
    P.unionTable.project k (x ++ v) = P.unionTable.project k (y ++ v) := by
  simp only [Table.project,List.map_append] at e ⊢
  rw [e]

theorem Respects.equal {E : Evidence} (r : Respects P o k E)
    (hs : (product P).Legal s) (ps : o <+: s) {x y : Word}
    (hx : Tail P s.length 1 x) (hy : Tail P s.length 1 y)
    (e : P.unionTable.project k x = P.unionTable.project k y) {z a b : ℕ}
    (f : E.holds (s ++ x) z a) (g : E.holds (s ++ y) z b) : a = b := by
  by_contra ne
  refine r (Tail.legal hs hx) (Tail.legal hs hy) (ps.trans (List.prefix_append _ _))
    (ps.trans (List.prefix_append _ _)) ?_ ⟨z,a,b,f,g,ne⟩
  simp only [Table.project,List.map_append] at e ⊢
  rw [e]

/-- The first four questions. A difference on a k-edge refutes the
promise and we wait for revision. Every returned edge is witnessed even
if the promise was false. -/
theorem meet_protocol (hs : (product P).Legal s) (ps : o <+: s)
    (room : 2 ≤ s.length) (drop : k ⊓ m < k) :
    Protocol P o k (Edge.seen (P := P) (s := s) (m := m)) 4 (fun _ => True) := by
  apply Protocol.split s (k ⊓ m) ps hs drop room
  intro u v z a b hu hv same ne
  obtain ⟨x,y,w,hx,hy,hw,e₁,e₂,e₃,e₄⟩ := P.stringMeet _ hu hv k m same
  have stages : (fun i => s.length + i - 2 + 1) = (fun i => s.length + i - 1) := by
    funext i
    omega
  rw [stages] at hx hy hw
  change Tail P s.length 1 x at hx
  change Tail P s.length 1 y at hy
  change Tail P s.length 1 w at hw
  have lx := ((P.unionTable.project_eq _ _ _).mp e₁).1.symm
  have ly := ((P.unionTable.project_eq _ _ _).mp e₂).1.symm.trans lx
  have lw := ((P.unionTable.project_eq _ _ _).mp e₃).1.symm.trans ly
  have lv := ((P.unionTable.project_eq _ _ _).mp e₄).1.symm.trans lw
  apply Protocol.middle (n := 0) (m := s.length + u.length) z (le_refl 1) (by omega)
    (Tail.legal hs hx) (Tail.legal hs hy) (Tail.legal hs hw)
    (ps.trans (List.prefix_append _ _)) (ps.trans (List.prefix_append _ _))
    (ps.trans (List.prefix_append _ _)) (by simp [lx]) (by simp [ly]) (by simp [lw])
  intro ν i j l hν
  have gu := (hu.relax (by decide : 1 ≤ 2)).append hν
  have gv := (hv.relax (by decide : 1 ≤ 2)).append (by rwa [lv])
  have gx := hx.append (by rwa [lx])
  have gy := hy.append (by rwa [ly])
  have gw := hw.append (by rwa [lw])
  by_cases consistent : a = i ∧ j = l
  · obtain ⟨rfl,rfl⟩ := consistent
    by_cases left : a ≠ j
    · apply Protocol.done (n := 0) (⟨x ++ ν,y ++ ν,z,a,j,gx,gy,append_project e₂ ν,left⟩ :
        Edge P s m)
      rintro E ⟨_,xx,yy,_⟩
      rw [List.append_assoc] at xx yy
      exact ⟨xx,yy⟩
    · obtain rfl := not_not.mp left
      apply Protocol.done (n := 0) (⟨w ++ ν,v ++ ν,z,a,b,gw,gv,append_project e₄ ν,ne⟩ :
        Edge P s m)
      rintro E ⟨⟨_,_,g⟩,_,_,ww⟩
      have h := E.mono (List.prefix_append _ ν) g
      rw [List.append_assoc] at h ww
      exact ⟨ww,h⟩
  · apply Protocol.wait
    rintro E ⟨⟨_,f,_⟩,xx,yy,ww⟩ r
    have h := E.mono (List.prefix_append _ ν) f
    rw [List.append_assoc] at h xx yy ww
    exact consistent ⟨r.equal hs ps gu gx (append_project e₁ ν) h xx,
      r.equal hs ps gy gw (append_project e₃ ν) yy ww⟩

/-- A prolongation has to work on the entire row, including inputs
outside the cone being separated. -/
def SeparatesPair {j : ℕ} (s t : Word) (p q : P.Letter j) (E : Evidence)
    (f : P.Letter j → Word) :=
  P.Prolongs (product P) j s.length f ∧ E.Clash (s ++ f p) (t ++ f q)

private theorem prolong {j n : ℕ} {f : P.Letter j → Word} {ν : Word}
    (b : P.Block j (fun i => s.length + i) n f) (hv : Tail P (s.length+n) 0 ν) :
    P.Prolongs (product P) j s.length (fun a => f a ++ ν) := by
  refine ⟨fun a d => by simp [(b.1 a).1,(b.1 d).1],?_,?_⟩
  · intro x hx len a
    apply Tail.legal hx (h := 0)
    rw [len]
    exact Tail.append (h := 0) (b.1 a).2 (by rwa [(b.1 a).1])
  · exact fun k a d e => append_project (b.2 k a d e) ν

/-- The last three questions. Transfer the difference above s across
the prescribed stems s and t by homogeneity. -/
theorem hom_protocol {j : ℕ} (hs : (product P).Legal s) (ht : (product P).Legal t)
    (ps : o <+: s) (pt : o <+: t) (len : t.length = s.length) (room : j+1 ≤ s.length)
    (p q : P.Letter j) (greatest : ∀ l, P.unionTable.rel l p.val q.val ↔ l ≤ m)
    (edge : Edge P s m) :
    Protocol P o k (SeparatesPair s t p q) 3 (fun E => Edge.seen E edge) := by
  obtain ⟨x,y,z,a,b,hx,hy,e,ne⟩ := edge
  have same (l : L) (h : P.unionTable.rel l p.val q.val) :
      P.unionTable.project l x = P.unionTable.project l y := by
    obtain ⟨bnd,rel⟩ := (P.unionTable.project_eq _ _ _).mp e
    exact (P.unionTable.project_eq _ _ _).mpr
      ⟨bnd,fun i hi => P.unionTable.antitone ((greatest l).mp h) (rel i hi)⟩
  obtain ⟨f,g,h,hf,hg,hh,u,v,w,r⟩ := P.stringHom _ p q hx hy
    (by intro i _; omega) same
  have stages : (fun i => s.length + i - 1 + 1) = (fun i => s.length + i) := by
    funext i
    omega
  rw [stages] at hf hg hh
  have ly := ((P.unionTable.project_eq _ _ _).mp e).1.symm
  have hc : P.Block j (fun i => s.length + i) x.length (fun _ => y) :=
    ⟨fun _ => by rw [← r]; exact hh.1 q,fun _ _ _ _ => rfl⟩
  have l₁ : (product P).Legal (t ++ f q) := by
    apply Tail.legal ht (h := 0)
    rw [len]
    exact (hf.1 q).2
  have l₂ := Tail.legal hs (h := 0) (x := g p) (P := P) (hg.1 p).2
  have l₃ : (product P).Legal (t ++ y) := by
    apply Tail.legal ht (h := 0)
    rw [len]
    exact hy.relax (by decide)
  apply Protocol.middle (n := 0) (m := s.length + x.length) z (by decide : 0 ≤ 1) (Nat.zero_le _)
    l₁ l₂ l₃ (pt.trans (List.prefix_append _ _)) (ps.trans (List.prefix_append _ _))
    (pt.trans (List.prefix_append _ _)) (by simp [len,(hf.1 q).1]) (by simp [(hg.1 p).1])
    (by simp [len,ly])
  intro ν i l c hν
  by_cases fst : a ≠ i
  · apply Protocol.done (fun d => f d ++ ν)
    rintro E ⟨⟨ax,_⟩,b₁,_,_⟩
    refine ⟨prolong hf hν,z,a,i,?_,?_,fst⟩
    · rw [← List.append_assoc,u]
      exact E.mono (List.prefix_append _ _) ax
    · rwa [← List.append_assoc]
  by_cases snd : l ≠ i
  · apply Protocol.done (fun d => g d ++ ν)
    rintro E ⟨_,b₁,b₂,_⟩
    refine ⟨prolong hg hν,z,l,i,?_,?_,snd⟩
    · rwa [← List.append_assoc]
    · rwa [← List.append_assoc,← v]
  by_cases third : l ≠ c
  · apply Protocol.done (fun d => h d ++ ν)
    rintro E ⟨_,_,b₂,b₃⟩
    refine ⟨prolong hh hν,z,l,c,?_,?_,third⟩
    · rwa [← List.append_assoc,← w]
    · rwa [← List.append_assoc,r]
  · have last : b ≠ c := by omega
    apply Protocol.done (fun _ => y ++ ν)
    rintro E ⟨⟨_,ay⟩,_,_,b₃⟩
    refine ⟨prolong hc hν,z,b,c,?_,?_,last⟩
    · rw [← List.append_assoc]
      exact E.mono (List.prefix_append _ _) ay
    · rwa [← List.append_assoc]

/-- Seven existential questions suffice for any prescribed pair. No global
least stable label or totality test is an input to the protocol. -/
theorem pair_protocol {j : ℕ} (hs : (product P).Legal s) (ht : (product P).Legal t)
    (ps : o <+: s) (pt : o <+: t) (len : t.length = s.length)
    (room : j+2 ≤ s.length) (p q : P.Letter j) (diff : ¬ P.unionTable.rel k p.val q.val) :
    Protocol P o k (SeparatesPair s t p q) 7 (fun _ => True) := by
  obtain ⟨m,hm⟩ := P.unionTable.greatest_agreement p.val q.val
  have drop : k ⊓ m < k :=
    lt_of_le_not_ge inf_le_left (fun e => diff ((hm k).mpr (le_trans e inf_le_right)))
  apply Protocol.bind (m := 3) (meet_protocol hs ps (by omega) drop)
  intro edge
  exact (hom_protocol hs ht ps pt len (by omega) p q hm edge).weaken fun _ e => e.2

end LIS.Full
