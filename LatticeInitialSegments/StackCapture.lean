module
public import LatticeInitialSegments.StackBranch

/-! Identify the degree of a total output on the physical limit directly
from the surviving calls. The witnesses are finite commitments together
with coverage records in the writer's log. -/
@[expose] public section
namespace LIS.Full.Machine
open scoped Computability
variable {next : Policy} {c : Computable₂ next} {r : Route} {src : Query.Source}
    {G : RealSeq} {L M : Type} [Lattice L] [BoundedOrder L] [Finite L] [Nontrivial L]
    [Lattice M] [BoundedOrder M] {D : Space M} {φ : Map M L}
    {d : ℕ} (P : Code.Presentation L d)

/-- The source need not have a given infinite branch. The writer covers
inputs whose images through the stack are arbitrarily long retained stems.
The two log witnesses can come from different real stages. -/
def Secured (c : Computable₂ next) (r : Route) (src : Query.Source) (i : ℕ) (k : L) :=
  let q := publication c
  let E := Dialogue.evidence src (q.parent r).rows
  ∀ n, ∃ e x t, Kept c e ∧ n < (stem e).length ∧ (product P).Legal x ∧
    x.length < (q.rows i t).length ∧ Covered P E k (q.rows i t) x ∧
    (q.parent r).Maps (src.2 ++ read (q.rows i t) x) (stem e)

variable {P} {i : ℕ} {k : L}

theorem Secured.parent (g : Secured P c r src i k)
    (base : (product P).Legal src.2) (good : ∀ t, Good P ((publication c).rows i t)) :
    Survives c r (product P) := by
  intro n
  obtain ⟨e,x,t,kept,b,hx,u,_,seen⟩ := g n
  exact ⟨e,_,kept,b,(cone P src.2 base).legal ((good t).legal u hx),seen⟩

/-- The surviving attempt computes the required projection. This theorem
allows any fixed base introduced by earlier restarts. It assumes neither
parent totality nor unbounded publication at the writer. -/
theorem Secured.capture (g : Secured P c r src i k) (lim : Follows c G)
    (base : (product P).Legal src.2) (laws : ((publication c).parent r).Laws (product P) D φ)
    (good : ∀ t, Good P ((publication c).rows i t))
    {t₀ : ℕ} (root : 0 < ((publication c).rows i t₀).length)
    (ns : Respects P (read ((publication c).rows i t₀) []) k
      (Dialogue.evidence src ((publication c).parent r).rows)) :
    let q := publication c
    let Ψ := FiniteUse.numbered src.1
    ∃ (T : Tree (product P) D φ) (F : Tree (product P) (product P) (Map.ident L)) (Z : RealSeq),
      (q.parent r).Reads T ∧ q.Reads i F ∧ (product P).Path Z ∧
      (T.comp (cone P src.2 base)).image (F.image Z) = G ∧
      ∀ Y, Ψ.Computes G Y →
        oracle Y ≡ᵀ oracle ((product P).tab.proj k (F.image Z)) := by
  intro q Ψ
  let E := Dialogue.evidence src (q.parent r).rows
  obtain ⟨T,rt,_,real⟩ := (g.parent base good).branch lim laws
  let M := T.comp (cone P src.2 base)
  have a : E.Realizes M Ψ := (real Ψ).above base
  have grow : (q.stream i).Progress (product P) := by
    intro n
    obtain ⟨e,x,t,_,big,hx,h,_,seen⟩ := g (M.height n)
    have val : M.node (read (q.rows i t) x) = stem e := seen.reads rt
    refine ⟨x,_,hx,⟨t,h,rfl⟩,?_⟩
    rw [← val,M.height_eq ((good t).legal h hx)] at big
    exact lt_of_not_ge fun le => big.not_ge (M.height_mono le)
  have total : q.Unbounded i := grow.unbounded good
  obtain ⟨F,rf⟩ := Publication.tree total good
  have along : ∀ n, ∃ x, (product P).Legal x ∧ n < ((M.comp F).node x).length ∧
      initial G ((M.comp F).node x).length = (M.comp F).node x ∧
        ∃ t, Covered P E k (q.rows i t) x := by
    intro n
    obtain ⟨e,x,t,kept,big,hx,h,rec,seen⟩ := g n
    have val : (M.comp F).node x = stem e := by
      change M.node (F.node x) = _
      rw [rf t x h]
      exact seen.reads rt
    exact ⟨x,hx,by rw [val]; exact ⟨big,lim e kept,t,rec⟩⟩
  obtain ⟨Z,hz,eq,often⟩ := (M.comp F).closed_with along
  rw [M.comp_image F hz] at eq
  obtain ⟨F',rf',capture⟩ := Publication.capture_of_covered a good often hz root ns
  have same : F'.image Z = F.image Z := by
    funext j
    obtain ⟨t,h⟩ := total (initial Z (j+1)).length
    unfold Tree.image
    rw [rf' t _ h,rf t _ h]
  rw [same,eq] at capture
  exact ⟨T,F,Z,rt,rf,hz,eq,capture⟩

end LIS.Full.Machine
