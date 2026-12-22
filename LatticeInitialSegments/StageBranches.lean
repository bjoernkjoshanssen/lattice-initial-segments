module
public import LatticeInitialSegments.StageStack

/-! Implement each of the three transitions on the same stack representation. -/
@[expose] public section
namespace LIS.Guess.Scheduler
open Execute

variable {R : Test} {X : RealSeq}

def stack (z : Data) := z.1.2.1
def now (z : Data) := z.1.2.2.2
def depth (z : Data) := z.2.1
def flag (z : Data) := z.1.2.2.1

theorem stack_pr : Primrec stack := by unfold stack; exact .comp .fst (.comp .snd .fst)
theorem now_pr : Primrec now := by unfold now; exact .comp .snd (.comp .snd (.comp .snd .fst))
theorem depth_pr : Primrec depth := by unfold depth; exact .comp .fst .snd
theorem flag_pr : Primrec flag := by unfold flag; exact .comp .fst (.comp .snd (.comp .snd .fst))

def job (i : Hurt R) : Repair.Task :=
  ⟨(victim i).2.E,i.val.x.now.E,(i.val.x.fits.previous _ _ _ (injury i).1).2.1,
    (victim i).2.p,i.val.x.now.p,(victim i).2.ok,i.val.x.now.ok⟩

def old (z : Data) := lookup (stack z) (depth z)
theorem old_pr : Primrec old := lookup_pr.comp stack_pr depth_pr

def corrected (z : Data) (p : Programs) : Description :=
  ((stack z).take (depth z) ++ [(false,old z)],true,(old z).1 ++ [false],p)

theorem corrected_pr : Primrec₂ corrected := by
  have o := old_pr.comp (Primrec.fst (β := Programs))
  exact (Primrec.list_concat.comp
    (Primrec.list_take.comp (depth_pr.comp .fst) (stack_pr.comp .fst))
    ((Primrec.const false).pair o)).pair ((Primrec.const true).pair
      ((Primrec.list_concat.comp (.comp .fst o) (.const false)).pair .snd))

theorem fixAction (req : Requirement) :
    Action X (fun i : Hurt R => ix i.val) (fun i => Result req i.val) := by
  have a := (Repair.repair X).pre (jx := fun i : Hurt R => ix i.val)
    (old_pr.pair now_pr).to_comp job (fun i => Prod.ext (lookup_eq i.property) rfl)
  apply a.seq
  apply Action.pure corrected_pr.to_comp
  rintro ⟨⟨i,p⟩,h⟩
  obtain ⟨G,t,e,g,r⟩ := h
  obtain ⟨save,cl,bad⟩ := injury i
  let w := past i ++ [(false,(victim i).2)]
  have eq : hist w = hist (past i) ++ [(false,(victim i).2.E)] := by simp [w,hist]
  let y : Config := ⟨w,true,⟨G,p,t⟩,by rw [eq]; exact (i.val.x.fits.pop save).push e g,
    by simp [w]⟩
  refine ⟨y,?_,.inl ⟨_,_,_,save,cl,bad,eq,rfl⟩,r,by simp [y,Config.state],
    record_injury save eq,?_⟩
  · change y.code = corrected (ix i.val) p
    change G.o = (victim i).2.E.o ++ [false] at e
    have u : old (ix i.val) = (victim i).2.book := lookup_eq i.property
    simp only [corrected,u,Config.code,y,w,books,List.map_append,List.map_cons,List.map_nil,
      past,List.map_take,Packed.book,e]
    rfl
  intro n E a _ same
  have le : n ≤ (hist (past i)).length := by
    by_contra ng
    have m := same _ _ _ save (Nat.lt_of_not_ge ng)
    change Saved (hist w) _ _ _ at m
    rw [eq] at m
    rcases split_last m with k|k
    · have := k.length_le; simp at this
    · simp at k
  exact push_anchor (j := false) g (a.2 _ _ _ save le)
    (fun u k H h => a.2 u k H (List.IsPrefix.trans h (shorter save))) eq rfl

abbrev Ready (R : Test) (b : Bool) := {i : Frame R // i.x.w.length ≤ i.n ∧ i.x.phase = b}

theorem clearStack {b} (i : Ready R b) : Clean R i.val.s (hist i.val.x.w) :=
  clean i.val (List.prefix_refl _) (by simpa [hist] using i.property.1)

def pushed (z : Data) (p : Programs) : Description :=
  (stack z ++ [(z.2.2,now z)],true,(now z).1 ++ [z.2.2],p)

theorem pushed_pr : Primrec₂ pushed := by
  have b : Primrec (fun z : Data × Programs => z.1.2.2) := .comp .snd (.comp .snd .fst)
  exact (Primrec.list_concat.comp (stack_pr.comp .fst) (b.pair (now_pr.comp .fst))).pair
    ((Primrec.const true).pair ((Primrec.list_concat.comp (.comp .fst (now_pr.comp .fst)) b).pair .snd))

theorem switchAction (req : Requirement) :
    Action X (fun i : Ready R false => ix i.val) (fun i => Result req i.val) := by
  obtain ⟨f,hf,t⟩ := Push.compile
  have prep : Primrec (fun z : Data => pushed z (f (now z,z.2.2))) :=
    pushed_pr.comp .id (hf.comp (now_pr.pair (.comp .snd .snd)))
  apply Action.pure prep.to_comp
  intro i
  let x := i.val.x
  let b := i.val.b
  let w := x.w ++ [(b,x.now)]
  have eq : hist w = hist x.w ++ [(b,x.now.E)] := by simp [w,hist]
  have g := x.now.E.switch_refines b
  let y : Config := ⟨w,true,⟨_,_,t _ _ x.now.ok b⟩,by rw [eq]; exact x.fits.push rfl g,
    by simp [w]⟩
  have bit : b = true ↔ Pass R i.val.s (hist x.w) := by
    unfold Pass
    rw [← x.fits.node]
    exact i.val.good.1
  have phase : x.state.phase = false := i.property.2
  refine ⟨y,?_,.inr (.inl ⟨clearStack i,phase,b,x.now.E,bit,eq,rfl⟩),g.roots,
    by simp [show i.val.x.state.phase = false from phase],?_,fun n E a _ _ => ?_⟩
  · simp only [Config.code,y,w,books,List.map_append,List.map_cons,List.map_nil]
    rfl
  · rintro v E (⟨rfl,_,rfl⟩|⟨k,h⟩) _
    · exact ⟨b,by rw [show y.state.stack = _ from eq]; exact List.prefix_refl _⟩
    · exact ⟨k,by rw [show y.state.stack = _ from eq]; exact List.IsPrefix.trans h (List.prefix_append _ _)⟩
  exact push_anchor (j := b) g a.1 a.2 eq rfl

def index (z : Data) := (stack z).length - 1
theorem index_pr : Primrec index := Primrec.nat_sub.comp (.comp .list_length stack_pr) (.const 1)

def prepare (z : Data) : Execute.Input :=
  (now z,index z,lookup (stack z) (request (index z)).1)
theorem prepare_pr : Primrec prepare :=
  now_pr.pair (index_pr.pair (lookup_pr.comp stack_pr (.comp .fst (request_pr.comp index_pr))))

def level (i : Ready R true) := (request ((hist i.val.x.w).length - 1)).1

theorem available (i : Ready R true) : level i < i.val.x.w.length := by
  have p := i.val.x.active i.property.2
  unfold level
  rw [show (hist i.val.x.w).length = i.val.x.w.length by simp [hist]]
  exact lt_of_le_of_lt (Nat.unpair_left_le _) (by omega)

def task (i : Ready R true) : Execute.Task :=
  let x := i.val.x
  let a := (x.w[level i]'(available i)).2
  ⟨hist x.w,x.now.E,x.fits,x.now.p,x.now.ok,a.E,a.p,a.ok,
    ⟨_,_,saved (available i),by
      change (hist (x.w.take (level i))).length = level i
      simp [hist,x,min_eq_left (available i).le]⟩⟩

theorem prepared (i : Ready R true) : prepare (ix i.val) = Execute.ix (task i) := by
  have e : index (ix i.val) = (hist i.val.x.w).length - 1 := by
    simp [index,stack,ix,Config.code,books,hist]
  unfold prepare
  rw [e]
  exact Prod.ext rfl (Prod.ext rfl (lookup_eq (available i)))

def finished (z : Data) (p : Programs) : Description := (stack z,false,(now z).1,p)

theorem runAction {s g : ℕ →. ℕ} (a : Action X Execute.ix (Execute.Result s g)) :
    Action X (fun i : Ready R true => ix i.val) (fun i => Result (allReq s g) i.val) := by
  have f : Primrec₂ finished :=
    (stack_pr.comp .fst).pair ((Primrec.const false).pair
      ((Primrec.fst.comp (now_pr.comp .fst)).pair .snd))
  apply (a.pre (jx := fun i : Ready R true => ix i.val) prepare_pr.to_comp task prepared).seq
  apply Action.pure f.to_comp
  rintro ⟨⟨i,p⟩,h⟩
  obtain ⟨F,t,e,r,l,q⟩ := h
  let x := i.val.x
  let y : Config := ⟨x.w,false,⟨F,p,t⟩,x.fits.strengthen e r,by simp⟩
  have phase : i.val.x.state.phase = true := i.property.2
  refine ⟨y,?_,.inr (.inr ⟨clearStack i,phase,rfl,rfl⟩),
    r.roots,fun _ _ => ⟨q,l⟩,fun _ _ u _ => u.resolve_left (by simp [phase]),
    fun _ _ b _ _ => ⟨b.1.trans r,b.2⟩⟩
  exact Prod.ext rfl (Prod.ext rfl (Prod.ext e rfl))

end LIS.Guess.Scheduler
