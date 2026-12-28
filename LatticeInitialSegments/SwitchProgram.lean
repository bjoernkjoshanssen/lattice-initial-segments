module
public import LatticeInitialSegments.StandardSwitch
public import LatticeInitialSegments.ParentStack

/-! Compile an edge and its current stem into a fixed frame. Supplying
a node of the diagram suffices to compute its standard levels. No
schedule or indices for the older, possibly partial, tree are inputs. -/
@[expose] public section
namespace LIS.Full.Switch
open Guess

theorem levels : Uniform (@id Node) (fun o => (space o).level) := by
  have w : Uniform (@id Node) (fun o => (space o).width) :=
    ⟨_,Split.width_comp.partrec,fun _ _ => rfl⟩
  exact w.levels

theorem levels_comp : Computable₂ (fun o => (space o).level) := by
  obtain ⟨_,c,h⟩ := levels
  exact c.of_eq_tot (fun z => Part.eq_some_iff.mp (h z.1 z.2))

abbrev Description := Edge × Word

noncomputable def image (d : Description) (x : Word) := d.2 ++ node d.1 x

theorem image_comp : Computable₂ image :=
  Computable.list_append.comp (.comp .snd .fst) (node_comp.comp (.comp .fst .fst) .snd)

/-- The caller can compute the exact height to request from the parent. -/
noncomputable def demand (d : Description) (n : ℕ) :=
  (image d (initial (fun _ => 0) n)).length

theorem demand_comp : Computable₂ demand := by
  have z : Primrec (initial (fun _ => 0)) :=
    Primrec.list_map (g := fun _ _ => 0) Primrec.list_range (.const 0)
  exact Computable.list_length.comp (image_comp.comp .fst (z.to_comp.comp .snd))

theorem room {z : Edge} {x y : Word} {n : ℕ} {ready : Word → Prop}
    (hx : (space z.1).Legal x) (hy : (space (child z)).Legal y)
    (grant : Room (table z.1) (image (z,x) y) (demand (z,x) n) ready) :
    Room (table (child z)) y n (fun w => ready (image (z,x) w)) :=
  Room.fixed (atStem z x hx) hy grant

def Compiles (gen : Description → Program) :=
  ∀ (z : Edge) (x : Word), ∀ hx : (space z.1).Legal x, Index (gen (z,x)) (Fixed.table (atStem z x hx))

theorem compiler : ∃ gen : Description → Program, Primrec gen ∧ Compiles gen := by
  obtain ⟨l,hl,cl⟩ := levels.compile
  have h : Uniform (@id Description) image := ⟨_,image_comp.partrec,fun _ _ => rfl⟩
  obtain ⟨v,hv,cv⟩ := h.compile
  obtain ⟨f,hf,cf⟩ := Fixed.compiler
  refine ⟨_,hf.comp ((hl.comp (child_pr.comp .fst)).pair hv),?_⟩
  intro z x hx
  exact cf _ _ (atStem z x hx) _ _ (cl _) (cv (z,x))

variable {gen : Description → Program} {z : Edge} {x y w : Word} {p : Publication}
  {r : Route}

def install (gen : Description → Program) (r : Route) (d : Description) :=
  push r (fixed (gen d))

theorem install_pr (h : Primrec gen) : Primrec₂ (install gen) := by
  have u := (Primrec.const (0 : ℕ)).pair (Primrec.option_some.comp (h.comp
    (Primrec.snd (α := Route))))
  exact (Primrec.fst.comp .fst).pair (Primrec.list_cons.comp u (.comp .snd .fst))

theorem Compiles.laws (h : Compiles gen) (hx : (space z.1).Legal x)
    {M : Type} [Lattice M] [BoundedOrder M] {D : Space M} {φ : Map M (Stage z.1)}
    (old : (p.parent r).Laws (space z.1) D φ) :
    (p.parent (install gen r (z,x))).Laws (space (child z)) D ((arrow z).comp φ) :=
  old.comp (Fixed.laws (h z x hx))

theorem Compiles.maps (h : Compiles gen) (hx : (space z.1).Legal x)
    (hy : (space (child z)).Legal y) :
    (p.parent (install gen r (z,x))).Maps y w ↔ (p.parent r).Maps (image (z,x) y) w := by
  let b := Fixed.stream (gen (z,x))
  change ((p.parent r).comp b).Maps y w ↔ _
  have mapped : b.Maps y (image (z,x) y) := Fixed.maps (h z x hx) hy
  rw [RowLog.maps_comp (Fixed.laws (h z x hx)) hy]
  exact ⟨fun ⟨_,u,v⟩ => (u.unique mapped) ▸ v,fun v => ⟨_,mapped,v⟩⟩

theorem Compiles.root (h : Compiles gen) (hx : (space z.1).Legal x) :
    (p.parent (install gen r (z,x))).Maps [] w ↔ (p.parent r).Maps x w := by
  rw [h.maps hx (show (space (child z)).Legal [] from (space _).zero_mem 0)]
  rw [show image (z,x) [] = x from List.append_nil _]

end LIS.Full.Switch
