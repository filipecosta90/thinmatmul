import StraightScanCode

namespace ThinMatmul.Straight.Add
open ScanCircuit PacketRecovery ScanCost CyclicScans WeightedRows
variable {I J : Type} {d B : Nat} [DecidableEq I] [DecidableEq J]
    (N : Transpose.Network Int J I) (mark : I → Bool) (C : Coded d)

def writePackets : Add (Fin C.w × List J) (Position N.inputs.entries d × Symbol d C.D) :=
  ((encode C.E).par (positions N.inputs.entries d)).route (fun v => (v.2,v.1.val)) id

def readPackets (i : Symbol d C.D) :
    Add (Position N.inputs.entries d × Symbol d C.D) (List J) :=
  load fun t => if h : t ∈ words N.inputs.entries d then some (⟨t,h⟩,i) else none

def passPackets (i : Symbol d C.D) :=
  (readPackets N C i).seq (startCode N mark d i.1.val)

def readRow (row : List I) : Add (Symbol d C.D × List I) (Fin C.w) :=
  (C.readBack (mask mark 1 8 d row)).route (fun i => (i,row)) id

def batchCode :=
  ((writePackets N C).seq (collect (passPackets N mark C) (symbols d C.D).entries)).seq
    (collect (readRow mark C) (requested N.outputs.entries mark 1 8 d))

variable (base : IntegerGates.Plain N.gates)
include base in
theorem batchCode_size :
    (batchCode N mark C).gates.length ≤ batchCost C.E (positions N.inputs.entries d).size
      (requested N.outputs.entries mark 1 8 d).length (costStart N mark 1 8 d) := by
  simp only [batchCode,seq_size,writePackets,route_size,par_size,encode_size,batchCost]
  apply Nat.add_le_add
  · apply Nat.add_le_add_left
    apply collect_size
    intro i _
    rw [passPackets,seq_size,readPackets,load_size,Nat.zero_add]
    exact (startCode_spec N mark d base _).1
  rw [Nat.mul_assoc _ C.w,Nat.mul_assoc _ _ 2]
  apply collect_size
  intro row hr
  obtain ⟨mem,want⟩ := List.mem_filter.mp hr
  have len := ((mem_words _ _ _).mp mem).1
  rw [readRow,route_size]
  refine Nat.le_trans (C.smallRun _ ?_) (budget_decode C.toSparse)
  apply (cutoff_le_iff (by decide : 0 < 2*8)).mpr
  unfold mask
  subst d
  exact word_coverage row mark (by decide) (of_decide_eq_true want)

include base in
theorem batchCode_eval (X : Fin C.w → List J → Int) (row : List I)
    (h : row ∈ requested N.outputs.entries mark 1 8 d) (j : Fin C.w) :
    (batchCode N mark C).eval (fun z => X z.1 z.2) (row,j) =
      oneBatch N mark 1 8 C.E C.C X row j := by
  simp only [batchCode,seq_eval,collect_eval _ _ _ _ h,readRow,route_eval,C.run,
    oneBatch,tensorRun,run_eq,recover,id_eq]
  refine congrArg (fun v => decode _ _ v j) ?_
  funext i
  simp only [Function.comp_apply,collect_eval _ _ _ _ ((symbols d C.D).covers i),
    passPackets,seq_eval,(startCode_spec N mark d base _).2]
  refine congrArg (fun v => runStart N mark 1 8 d v i.1.val row) ?_
  funext t
  simp only [readPackets,load_eval,PacketRecovery.extend]
  split
  · simp only [Option.map_some,Option.getD_some,writePackets,route_eval,id_eq,par_eval,
      encode_eval,Function.comp_apply]
  · rfl

def blockCode (B : Nat) (k : Nat) : Add (Fin B × List J) (Fin C.w × List J) :=
  load fun p => if h : k*C.w + p.1.val < B then some (⟨_,h⟩,p.2) else none

def scansCode (B : Nat) : Add (Fin B × List J) (Fin B × List I) :=
  let one := fun k => (blockCode C B k).seq (batchCode N mark C)
  (collect one (List.range (cutoff B C.w))).select (fun p =>
    (p.1.val/C.w,p.2,⟨p.1.val%C.w,Nat.mod_lt _ C.pos⟩))

include base in
theorem scansCode_size :
    (scansCode N mark C B).gates.length ≤ allCost N mark 1 8 C.E B := by
  rw [scansCode,select_size,allCost]
  refine Nat.le_trans (collect_size _ _ (batchCost C.E (positions N.inputs.entries d).size
    (requested N.outputs.entries mark 1 8 d).length (costStart N mark 1 8 d)) ?_) ?_
  · intro i _
    rw [seq_size,blockCode,load_size,Nat.zero_add]
    exact batchCode_size N mark C base
  rw [List.length_range];exact Nat.le_refl _

include base in
theorem scansCode_eval (X : Fin B → List J → Int) (i : Fin B) (row : List I)
    (h : row ∈ requested N.outputs.entries mark 1 8 d) :
    (scansCode N mark C B).eval (fun p => X p.1 p.2) (i,row) =
      allBatches N mark 1 8 C.E C.C C.pos X i row := by
  have e (k : Nat) : (blockCode C B k).eval (fun p => X p.1 p.2) =
      (fun p => block X k p.1 p.2) := by
    funext p
    simp only [blockCode,load_eval,block]
    split <;> rfl
  rw [scansCode,select_eval,collect_eval _ _ _ _ (List.mem_range.mpr (batch_lt C.pos i)),
    seq_eval,e,batches_read N mark 1 8 C.E C.C C.pos _ i row h]
  exact batchCode_eval N mark C base _ _ h _

end ThinMatmul.Straight.Add
