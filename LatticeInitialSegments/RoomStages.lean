module
public import LatticeInitialSegments.RoomReady

/-! The cost of the administrative steps in real time. Entry saves
exactly the rows that the controller will read. On return the writer
discipline suffices to validate the pending publication. -/
@[expose] public section
namespace LIS.Full.Splitting.Cover
open Guess Machine Encodable
set_option synthInstance.maxSize 4096

variable {p : Policy} {hp : Computable₂ p} {M : Engine} {j t : ℕ}
  {ps : Pending} {ids : List ℕ} {b : Reply} {w : Work} {i : ℕ}

structure At (hp : Computable₂ p) (t : ℕ) (ps : Pending) (ids : List ℕ)
    (ins : Instruction) : Prop where
  clean : (Machine.watch (publication hp)).Sound (history p t)
  pile : (run p t).1.2 = (ps,ids)
  next : Offers p t (run p t) ins

theorem At.step {op : Op} {n v : ℕ} (h : At hp t ps ids (note op n v))
    (ok : Allowed (registry p t) (run p t).1 op := by intro e; cases e) :
    (Machine.watch (publication hp)).Sound (history p (t+1)) ∧
    (run p (t+1)).1 = act (run p t).1 op ∧
    out p (t+1) = out p t ∧ TrialJump.key (top (history p (t+1))) = (n,v) := by
  obtain ⟨clean,reg,same,key⟩ := ordinary hp h.clean (h.next ok)
  exact ⟨clean,reg,same.trans (List.append_nil _),by rw [key,TrialJump.key]; exact unpack_encode _⟩

theorem At.descend {q : Packet} (h : At hp t ps ids (down j q)) (H : Handler M j p) :
    out p (t+1) = out p t ∧
    At hp (t+1) ps ids (visit j q (run p (t+1)).1.1) := by
  obtain ⟨clean,reg,same,key⟩ := h.step
  exact ⟨same,clean,by rw [reg]; exact h.pile,H.descend _ _ _ key⟩

theorem At.enter {d : Ticket} (h : At hp t ps (i :: ids) (beginCall j d))
    (H : Handler M j p) :
    out p (t+1) = out p t ∧
    At hp (t+1) ((i,(publication hp).rows i t) :: ps) ids (M.invoke j d []) := by
  obtain ⟨clean,reg,same,key⟩ := h.step
  refine ⟨same,clean,?_,fun _ => H.start _ _ _ key⟩
  rw [reg]
  change (Machine.enter (run p t).1).2 = _
  rw [Machine.enter,h.pile]
  rfl

theorem At.publish {l rows : List Rows} (pre : l <+: rows)
    (good : Good (table (owner p t i)) rows)
    (h : At hp t ((i,l) :: ps) ids (returning j b (rows.drop l.length :: w)))
    (H : Handler M j p) :
    out p (t+1) = out p t ∧ (publication hp).rows i (t+1) = rows ∧
    At hp (t+1) ps (i :: ids) (returning j b w) := by
  have step : At hp t ((i,l) :: ps) ids
      (note (4,rows.drop l.length) (j+3) (encode (b,w))) := h
  have whole : l ++ rows.drop l.length = rows := by
    obtain ⟨s,rfl⟩ := pre
    rw [List.drop_left]
  have valid : Allowed (registry p t) (run p t).1 (4,rows.drop l.length) := by
    rw [show (run p t).1 = ((run p t).1.1,(i,l) :: ps,ids) from Prod.ext rfl h.pile]
    intro _
    change Good (table (owner p t i)) (l ++ rows.drop l.length)
    rwa [whole]
  obtain ⟨clean,reg,same,key⟩ := step.step valid
  have bound : i < (run p t).1.1.length := by
    apply ((publication hp).reachable t).safe.current.issued
    change i ∈ (control (run p t).1.2).keys
    rw [h.pile]
    exact Control.key_mem (r := ⟨i,l⟩) (List.mem_cons_self)
  have eq : (run p (t+1)).1 = ((run p t).1.1.set i rows,ps,i :: ids) := by
    rw [reg]
    change Machine.publish (run p t).1 (rows.drop l.length) = _
    rw [Machine.publish,h.pile]
    change ((run p t).1.1.set i (l ++ rows.drop l.length),ps,i :: ids) = _
    rw [whole]
  refine ⟨same,?_,clean,by rw [eq],H.ascend _ _ _ _ key⟩
  change logs (run p (t+1)).1.1 i = rows
  rw [eq]
  simp [logs,List.getD_eq_getElem?_getD,List.getElem?_set_self bound]

theorem At.delivered (h : At hp t [] ids (returning j b [])) :
    (Machine.watch (publication hp)).Sound (history p (t+1)) ∧
    (run p (t+1)).1.2 = ([],ids) ∧ out p (t+1) = out p t ∧
    TrialJump.key (top (history p (t+1))) = (j+4,encode b) := by
  have step : At hp t [] ids (note (0,[]) (j+4) (encode b)) := h
  obtain ⟨clean,reg,same,key⟩ := step.step
  exact ⟨clean,by rw [reg]; exact h.pile,same,key⟩

end LIS.Full.Splitting.Cover
