module
public import LatticeInitialSegments.MachineLimit
public import LatticeInitialSegments.Fusion

/-! A surviving stack gives an actual branch in its product. Requiring
arbitrarily long physical images is enough. No source path or oracle for
the permanent history is part of the hypothesis. -/
@[expose] public section
namespace LIS
variable {L M : Type} [Lattice L] [BoundedOrder L] [Lattice M] [BoundedOrder M]
  {S : Space L} {D : Space M} {φ : Map M L} {G : RealSeq}

/-- The same unbounded set of witnesses recovers a branch and supplies
arbitrarily long source prefixes satisfying a local property. -/
theorem Tree.closed_with (T : Tree S D φ) {R : Word → Prop}
    (often : ∀ n, ∃ x, S.Legal x ∧ n < (T.node x).length ∧
      initial G (T.node x).length = T.node x ∧ R x) :
    ∃ Z, S.Path Z ∧ T.image Z = G ∧ ∀ j, ∃ m > j, R (initial Z m) := by
  have branch : T.Branch G := by
    apply T.closed
    intro n
    obtain ⟨x,h,b,eq,_⟩ := often n
    exact ⟨x,h,b,eq⟩
  obtain ⟨Z,hz,eq⟩ := branch
  refine ⟨Z,hz,eq,?_⟩
  intro j
  obtain ⟨x,h,b,e,r⟩ := often (T.height j)
  have lt : j < x.length := by
    rw [T.height_eq h] at b
    exact lt_of_not_ge fun l => b.not_ge (T.height_mono l)
  have same : initial Z x.length = x := by
    apply T.injective_on (S.legal_of_mem (S.mem_level hz _)) h
    rw [← T.image_initial hz,eq,← T.height_eq h]
    exact e
  exact ⟨_,lt,by rwa [same]⟩

namespace Full

theorem RowLog.Maps.reads {b : RowLog} {T : Tree S D φ} (r : b.Reads T)
    {x y : Word} (m : b.Maps x y) : T.node x = y := by
  obtain ⟨t,h,eq⟩ := m
  exact (r t x h).trans eq

namespace Machine
variable {next : Policy} {c : Computable₂ next} {r : Route}

/-- Survival is stated directly on permanent events and published words. -/
def Survives (c : Computable₂ next) (r : Route) (S : Space L) :=
  ∀ n, ∃ e x, Kept c e ∧ n < (stem e).length ∧ S.Legal x ∧
    ((publication c).parent r).Maps x (stem e)

theorem Survives.progress (h : Survives c r S) : Progress c := by
  intro n
  obtain ⟨e,_,k,b,_⟩ := h n
  exact ⟨e,k,b⟩

theorem Survives.growth (h : Survives c r S) :
    ((publication c).parent r).Progress S := by
  intro n
  obtain ⟨e,x,_,b,hx,m⟩ := h n
  exact ⟨x,_,hx,m,b⟩

/-- All the words in the recovered map agree with the real publications,
including those made along subsequently discarded histories. -/
theorem Survives.branch (h : Survives c r S) (lim : Follows c G)
    (good : ((publication c).parent r).Laws S D φ) :
    ∃ T : Tree S D φ, ((publication c).parent r).Reads T ∧ T.Branch G ∧
      ∀ Ψ, (observed ((publication c).parent r).rows Ψ).Realizes T Ψ := by
  obtain ⟨T,read,real⟩ := h.growth.recover good
  refine ⟨T,read,T.closed ?_,real⟩
  intro n
  obtain ⟨e,x,k,b,hx,m⟩ := h n
  exact ⟨x,hx,by rw [m.reads read]; exact ⟨b,lim e k⟩⟩

/-- Survival descends the entire chain of fixed and growing frames. -/
theorem Survives.older {f : Frame} {A : Space M} (h : Survives c (push r f) S)
    (good : ((publication c).frame f).Laws S A φ) : Survives c r A := by
  intro n
  obtain ⟨e,x,k,b,hx,m⟩ := h n
  rw [Publication.parent_push,RowLog.maps_comp good hx] at m
  obtain ⟨y,inner,outer⟩ := m
  exact ⟨e,y,k,b,inner.legal good hx,outer⟩

end Machine
end Full
end LIS
