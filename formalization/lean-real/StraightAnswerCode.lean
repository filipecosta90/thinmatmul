import StraightRouteCode

namespace ThinMatmul.Straight.Add
open Panel DisjointRecovery ScanCircuit Universal

section
variable {I J : Type}
def scatter [DecidableEq J] (g : I → J) (l : List I) : Add I J :=
  let state := l.foldl (Emit.init g) Emit.blank
  ⟨state.gates,state.addr⟩

theorem scatter_size [DecidableEq J] (g : I → J) (l : List I) :
    (scatter g l).gates.length = l.length := (Emit.load g (fun _ => 0) l).1

theorem scatter_eval [DecidableEq J] (g : I → J) (l : List I) (x : Input I) :
    (scatter g l).eval x = Transpose.scatter g x l :=
  funext fun j => ((Emit.load g x l).2 j).2

def lookupCode [DecidableEq J] (g : I → J) (l : List I) : Add I J :=
  load fun j => lookup j none (l.map fun i => (g i,some i))

theorem lookupCode_eval [DecidableEq J] (g : I → J) (l : List I) (x : Input I) (j : J) :
    (lookupCode g l).eval x j = lookup j 0 (l.map fun i => (g i,x i)) := by
  simp only [lookupCode,load_eval]
  induction l with
  | nil => rfl
  | cons i l ih =>
    simp only [List.map_cons,lookup]
    split
    · rfl
    exact ih

def formCode (f : J → Add I Unit) : Form J → Add I Unit
  | .zero => load (fun _ => none)
  | .read i => f i
  | .add a b => diff false (formCode f a) (formCode f b)
  | .sub a b => diff true (formCode f a) (formCode f b)

theorem formCode_size (f : J → Add I Unit) (h : ∀ i, (f i).gates.length = 1)
    (g : Form J) : (formCode f g).gates.length = g.cost + (reads g).length := by
  induction g <;>
    simp only [formCode,diff_size,load_size,Form.cost,reads,List.length_cons,List.length_nil,
      List.length_append, *] <;> omega

theorem formCode_eval (f : J → Add I Unit) (g : Form J) (x : Input I) (y : Input J)
    (h : ∀ i ∈ reads g, (f i).eval x () = y i) :
    (formCode f g).eval x () = linear y g := by
  induction g with
  | zero => rfl
  | read i => exact h i List.mem_cons_self
  | add g k ih jh | sub g k ih jh =>
    simp only [formCode,diff_eval,linear,
      ih (fun i hi => h i (List.mem_append_left _ hi)),
      jh (fun i hi => h i (List.mem_append_right _ hi)),ite_true,Bool.false_eq_true,ite_false]
end

variable {n Q s : Nat} (B : Batch Q s n) (g : B.Ready)
local instance : DecidableEq (BSlot B) :=
  inferInstanceAs (DecidableEq (BRow B ⊕ BWord B × BWord B × BPos B))

abbrev Data := (BLabel B × BPos B) ⊕ (BLabel B × Option (BWord B × BPos B))

def gatherCode : Add (Fin (keys B).length) (Data B) :=
  let inCode := lookupCode (keys B).get (List.finRange (keys B).length)
  let m := (faceOn B.alpha B.nd (ready_d g).1 (store B) B.z).route
    (fun p => (p.1,.inl p.2)) id
  let c := (scatter (target B.C) (slots (long B) (short B) B.C)).repeatOn (store B)
  inCode.seq (m.pair c)

def deltaCode (j : Fin Q) (i : Fin s) (t : BLabel B) : Add (Data B) Unit :=
  let key := pick (short B) B.enough j
  let row := selectRow B.alpha B.z B.ps (B.C key) i
  diff true (send (fun _ => .inl (t,row))) (send (fun _ => .inr (t,some (key,row))))

def outputs : Add (Data B) (columns Q s n) :=
  let a := fun j i k => formCode (deltaCode B j i) (formAt B j k)
  let b := fun j i => collect (a j i) (List.finRange n)
  let c := fun j => collect (b j) (List.finRange s)
  (collect c (List.finRange Q)).select fun p => (p.1,p.2.1,p.2.2,())

theorem outputs_size : (outputs B).gates.length ≤ B.recoveryCost := by
  rw [outputs,select_size]
  refine collect_bound _ _ (fun j => s*((List.finRange n).map (fee B j)).sum) ?_
  intro j _
  conv => rhs;lhs;rw [← List.length_finRange (n:=s)]
  refine collect_size _ _ _ ?_
  intro i _
  refine collect_bound _ _ (fee B j) ?_
  intro k _
  rw [formCode_size _ (fun _ => rfl)]
  exact Nat.le_refl _

def answerCode := (gatherCode B g).seq (outputs B)

theorem answerCode_size :
    (answerCode B g).gates.length ≤ 2000000006*(Q*s*s) := by
  rw [answerCode,seq_size]
  have c := (faceOn_spec B.alpha B.nd (ready_d g).1 (store B) g.large (ready_d g).2 B.z).1
  have d := outputs_size B
  rw [gatherCode,seq_size,pair_size,route_size,repeat_size,scatter_size,lookupCode,
    load_size,Nat.zero_add]
  refine Nat.le_trans (Nat.add_le_add (Nat.add_le_add c (Nat.le_refl _)) d) ?_
  rw [g.full]
  have a := Nat.mul_le_mul_right (s*s) (Nat.mul_le_mul_left 1000000000 g.storage_length.2)
  have p : (store B).length*(slots (long B) (short B) B.C).length ≤ 4*(Q*s*s) := by
    have h := g.products
    rw [Batch.cost,wires_size] at h
    exact h
  have w := g.recovery
  unfold store at *
  grind

theorem answerCode_eval : (answerCode B g).eval = answer B := by
  funext x p
  obtain ⟨j,i,k⟩ := p
  simp only [answerCode,seq_eval,outputs,select_eval,collect_eval _ _ _ _ (List.mem_finRange _)]
  let key := pick (short B) B.enough j
  let row := selectRow B.alpha B.z B.ps (B.C key) i
  apply formCode_eval
  intro t ht
  have mem := (only_iff _ _).mp (recovery_in_storage B.alpha (short B) key _
    (B.sep.2.1 (pick B.ss B.room k) (List.getElem_mem _))) t ht
  have mr : row ∈ storage B.alpha B.d := storage_covers _ _ (.inl (by
    unfold row selectRow
    rw [free_clip]
    have := B.half key
    omega))
  have mainEq : readBack (long B) (short B) B.C (table B x) t key row =
      marginal (long B) (main B x t) row - sub B x t (some (key,row)) := by
    unfold readBack marginal fiber sub
    rw [scatter_corrections (long B) (short B) B.C _ (indices_nodup _ B.nd _)
      key (indices_cover ..)]
    unfold row selectRow
    rw [free_clip]
    rfl
  refine Eq.trans ?_ mainEq.symm
  have m := (faceOn_spec B.alpha B.nd (ready_d g).1 (store B) g.large (ready_d g).2 B.z).2
  simp only [deltaCode,diff_eval,send_eval,ite_true,gatherCode,seq_eval,pair_eval,Sum.elim_inl,
    Sum.elim_inr,route_eval,id_eq]
  rw [m _ t mem row mr,repeat_eval _ _ _ _ mem,scatter_eval]
  simp only [Function.comp_apply,lookupCode_eval]
  rfl

end ThinMatmul.Straight.Add
