module
public import LatticeInitialSegments.DiagonalQuery

/-! A lasting choice gives a forcing certificate when the monitored
factor turns out to be total. No totality assumption is used by the
scheduler when it asks the question. -/
@[expose] public section
namespace LIS.Full.Splitting.Priority.Diag
open Guess Machine Cover Encodable
set_option synthInstance.maxSize 4096

variable {o v : Node} {m : RowLog} {n j e : ℕ} {u w a b x : Word}
  {h : v <+: o} {Q : Tree (Switch.space o) (Switch.space v) (Stage.transition h)}

theorem moves (h : v <+: o) (ha : Small v a) :
    (Stage.transition h).toFun (Split.label v a) = Split.label o a := by
  change Stage.move h _ = _
  rw [label_eq ha,Stage.move_word,label_eq (Stage.grow h ha)]

private theorem difference {u w : Word} (ne : u ≠ w) (len : u.length = w.length) :
    ∃ y < u.length, u.getD y 0 ≠ w.getD y 0 := by
  by_contra! g
  apply ne
  apply List.ext_getElem len
  intro i hi hj
  simpa only [List.getD_eq_getElem?_getD,List.getElem?_eq_getElem hi,
    List.getElem?_eq_getElem hj,Option.getD_some] using g i hi

private theorem snapshot (readQ : m.Reads Q) {l : List Rows} {t : ℕ} (pre : l <+: m.rows t)
    (b : x.length < l.length) : read l x = Q.node x :=
  (read_prefix pre _ b).trans (readQ _ _ (b.trans_le pre.length_le)).symm

theorem Chosen.cert (chosen : Chosen m (o,n,u,w) x) (ok : Separates o n (u,w))
    (req : Guess.request n = (j,e,a,b)) (old : prior o n = v)
    (ha : Small v a) (hb : Small v b) (fail : ¬ Below o a b)
    (all : m.Unbounded) (readQ : m.Reads Q) :
    ∃ y, Q.Cert (Split.label v a) (Split.label v b) (FiniteUse.numbered e) x y := by
  have onDuty : Guess.active (o,o,n) := by
    simp only [Guess.active,req]
    exact ⟨Stage.grow h ha,Stage.grow h hb,fail⟩
  obtain ⟨hu,hw,cond⟩ := ok
  obtain ⟨agree,differ⟩ := cond onDuty
  simp only [req,Split.πw] at agree differ
  have first : u.length = 1 := (Switch.space o).length_of_mem hu
  have same : u.length = w.length := first.trans ((Switch.space o).length_of_mem hw).symm
  have sep : (Switch.space v).tab.project (Split.label v a) (Q.node u) ≠
      (Switch.space v).tab.project (Split.label v a) (Q.node w) := by
    rw [Ne,Q.transfer _ hu hw,moves h ha]
    exact differ
  have len := Q.lengths hu hw
  rcases chosen with ⟨ex,no⟩|⟨t,l,⟨z,y,k⟩,pre,yes,rfl⟩
  · subst x
    obtain ⟨y,lt,diff⟩ := difference sep (by simp [Table.project,len])
    have bound : y < (Q.node u).length := by simpa [Table.project] using lt
    refine ⟨y,(Switch.space o).legal_of_mem hu,bound,?_⟩
    intro z legal ans
    obtain ⟨t,long⟩ := all (u ++ z).length
    have left : u.length < (m.rows t).length := by simp at long; omega
    have right : w.length < (m.rows t).length := same ▸ left
    apply no
    refine ⟨t,m.rows t,(z,y,[]),List.prefix_refl _,?_⟩
    simp only [TestAt,req,Split.πw,← readQ t u left,← readQ t w right,
      ← readQ t (u ++ z) long]
    rw [old]
    exact ⟨legal,long,bound,diff,ans⟩
  · simp only [TestAt,req,Split.πw] at yes
    rw [old] at yes
    obtain ⟨legal,long,lt,diff,ans⟩ := yes
    have left : u.length < l.length := by simp at long; omega
    have right : w.length < l.length := same ▸ left
    rw [snapshot readQ pre left] at lt
    rw [snapshot readQ pre left,snapshot readQ pre right] at diff
    rw [snapshot readQ pre long,snapshot readQ pre left] at ans
    have good := (Switch.space o).replace_stem legal ((Switch.space o).legal_of_mem hw) same
    have level : w ++ z ∈ (Switch.space o).level (u ++ z).length := by
      simpa only [Space.Legal,List.length_append,same] using good
    have eq := (Q.transfer (Split.label v b) legal level).mpr (by
      rw [moves h hb]
      simp only [Table.project,List.map_append] at agree ⊢
      exact congrArg (fun t => t ++ _) agree)
    erw [eq] at ans
    have stem := (Q.order hw good).mpr (List.prefix_append w z)
    have yw : y < (Q.node w).length := lt.trans_le len.le
    refine ⟨y,good,yw.trans_le stem.length_le,?_⟩
    intro r legal' correct
    have ext := (Q.order good legal').mpr (List.prefix_append (w ++ z) r)
    apply diff
    exact (Option.some.inj (((FiniteUse.numbered e).persists (ext.map _) ans).symm.trans
      correct)).trans (prefix_get (stem.map _) (by simpa using yw)).symm

theorem defeats_path {A B : Stage v} {Ψ : Functional} {y : ℕ} {Y : RealSeq}
    (cert : Q.Cert A B Ψ x y) (legal : (Switch.space o).Path Y)
    (stem : LIS.initial Y x.length = x) :
    ¬ Ψ.Computes (Guess.project B (Q.image Y)) (Guess.project A (Q.image Y)) := by
  intro comp
  obtain ⟨k,ans⟩ := comp y
  let n := max x.length k
  have pre := initial_prefix Y (show x.length ≤ n from le_max_left _ _)
  rw [stem] at pre
  obtain ⟨z,eq⟩ := pre
  have h := (Switch.space o).legal_of_mem ((Switch.space o).mem_level legal n)
  have e := Q.image_initial legal x.length
  rw [stem] at e
  have lt : y < Q.height x.length := by rw [← Q.height_eq cert.1]; exact cert.2.1
  have seen := initial_prefix (Q.image Y) (show k ≤ Q.height n from
    (le_max_right _ _).trans (Q.growth n))
  rw [Q.image_initial legal n] at seen
  rw [← eq] at h seen
  apply cert.2.2 z h
  rw [← e,Table.project_initial,initial_get _ lt]
  unfold Guess.project at ans
  rw [← Table.project_initial] at ans
  exact Ψ.persists (seen.map _) ans

end LIS.Full.Splitting.Priority.Diag
