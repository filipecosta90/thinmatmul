import ThinMatmul.SignedScans

/-!
# Executing both shared scans with sparse signed decoders

A fixed table of addition programs, indexed by the successful starts,
serves both directions. The per-row cost is summed over exactly the
requested words. Forward and reverse scans use the original base
network and its transpose verbatim.
-/
namespace ThinMatmul.SignedPacket
open Lean.Grind ThinMatmul.PacketRecovery ThinMatmul.ScanCircuit
open ThinMatmul.Transpose (Network)
open ThinMatmul.ScanCost ThinMatmul.WeightedRows
universe u
variable {I J : Type} {K : Type u} [CommRing K] {d w D B a b : Nat}

abbrev Programs (w d D : Nat) := (Nat → Bool) → DecoderProgram w d D

structure Implements (c : MarkedRows.Code K a b d) (P : Programs c.w d c.D) : Prop where
  ok : ∀ g, Signed (c.C g) g (P g)
  fwd : ∀ g, forwardCost (P g) ≤ c.w * (symbols d c.D).size * 2
  rev : ∀ g, backwardCost (P g) ≤ c.w * (symbols d c.D).size * 2

theorem Realized.exists_programs {c : MarkedRows.Code K a b d} (h : Realized c) :
    ∃ P, Implements c P :=
  ⟨fun g => Classical.choose (h g), fun g => (Classical.choose_spec (h g)).1,
    fun g => (Classical.choose_spec (h g)).2.1, fun g => (Classical.choose_spec (h g)).2.2⟩

variable (N : Network K J I) (mark : I → Bool)
  (c : MarkedRows.Code K a b d) (P : Programs c.w d c.D)

def rowCosts (cost : DecoderProgram c.w d c.D → Nat) :=
  ((requested N.outputs.entries mark a b d).map fun row =>
    cost (P (mask mark a b d row))).sum

def costAll (B : Nat) :=
  cutoff B c.w * ((positions N.inputs.entries d).size * c.E.cost +
    (symbols d c.D).size * costStart N mark a b d +
    rowCosts N mark c P forwardCost)

def costReverse (B : Nat) :=
  cutoff B c.w * (N.inputs.size^d * c.E.reverseCost (symbols d c.D).entries +
    (symbols d c.D).size * backCostStart N mark a b d +
    rowCosts N mark c P backwardCost)

theorem row_bound (cost : DecoderProgram c.w d c.D → Nat)
    (h : ∀ g, cost (P g) ≤ c.w * (symbols d c.D).size * 2) :
    rowCosts N mark c P cost ≤
      (requested N.outputs.entries mark a b d).length*c.w*(symbols d c.D).size*2 := by
  unfold rowCosts
  generalize requested N.outputs.entries mark a b d = l
  induction l with
  | nil => simp
  | cons i l ih =>
    rw [List.map_cons,List.sum_cons,List.length_cons,Nat.succ_mul,Nat.add_mul,Nat.add_mul]
    exact Nat.le_trans (Nat.add_le_add (h _) ih) (Nat.le_of_eq (Nat.add_comm ..))

variable [DecidableEq I] [DecidableEq J]

def forwardBatch (X : Fin c.w → List J → K) : List I → Fin c.w → K :=
  let enc := (positions N.inputs.entries d).entries.map fun t =>
    (t,c.E.eval (fun j => X j t.val))
  let scan := (symbols d c.D).entries.map fun s =>
    let x := fun t => Schedule.lookup t (enc.map (fun u => (u.1,u.2 s)))
    (s,runStart N mark a b d (extend N.inputs.entries d x) s.1.val)
  fun row => forward (P (mask mark a b d row))
    (fun s => Schedule.lookup s (scan.map (fun t => (t.1,t.2 row))))

def backwardRow (Y : Fin c.w → List I → K) (row : List I) : Symbol d c.D → K :=
  if cutoff (a*d) b ≤ row.countP mark then
    backward (P (mask mark a b d row)) (fun i => Y i row)
  else fun _ => 0

def backwardBatch (Y : Fin c.w → List I → K) : List J → Fin c.w → K :=
  let packets := (symbols d c.D).entries.map fun s =>
    (s,backStart N mark a b d (fun row => backwardRow mark c P Y row s) s.1.val)
  fun t => c.E.reverse (symbols d c.D).entries
    (fun s => Schedule.lookup s (packets.map (fun e => (e.1, e.2 t))))

def runAll (X : Fin B → List J → K) : Fin B → List I → K :=
  let tables := (List.range (cutoff B c.w)).map fun k =>
    let vals := forwardBatch N mark c P (block X k)
    (k,(requested N.outputs.entries mark a b d).map fun row =>
      (row,(List.finRange c.w).map (fun j => (j, vals row j))))
  fun i row =>
    let j : Fin c.w := ⟨i.val % c.w, Nat.mod_lt _ c.pos⟩
    lookup j 0 (lookup row [] (lookup (i.val / c.w) [] tables))

def runReverse (Y : Fin B → List I → K) : Fin B → List J → K :=
  let batches := (List.range (cutoff B c.w)).map fun k =>
    let batch := backwardBatch N mark c P (block Y k)
    (k,(words N.inputs.entries d).map fun t => (t,batch t))
  fun i t =>
    let j : Fin c.w := ⟨i.val % c.w, Nat.mod_lt _ c.pos⟩
    lookup t (fun _ => 0) (lookup (i.val / c.w) [] batches) j

variable (h : Implements c P)
include h

omit [DecidableEq I] [DecidableEq J] in
theorem cost_le (B : Nat) : costAll N mark c P B ≤ allCost N mark a b c.E B ∧
    costReverse N mark c P B ≤ reverseAllCost N mark a b c.E B :=
  ⟨Nat.mul_le_mul_left _ (Nat.add_le_add_left (row_bound N mark c P _ h.fwd) _),
   Nat.mul_le_mul_left _ (Nat.add_le_add_left (row_bound N mark c P _ h.rev) _)⟩

theorem forward_batch_eq (X : Fin c.w → List J → K) :
    forwardBatch N mark c P X = oneBatch N mark a b c.E c.C X := by
  funext row
  simp only [forwardBatch,(h.ok _).compute]
  rfl

theorem backward_batch_eq (Y : Fin c.w → List I → K) :
    backwardBatch N mark c P Y = reverseBatch N mark a b c.E c.C Y := by
  have e : backwardRow mark c P Y = injectRow mark a b c.C Y := by
    funext row
    simp only [backwardRow,injectRow,(h.ok _).transpose]
  rw [backwardBatch,e]
  rfl

theorem run_eq (X : Fin B → List J → K) :
    runAll N mark c P X = allBatches N mark a b c.E c.C c.pos X := by
  simp only [runAll,forward_batch_eq N mark c P h]
  rfl

theorem reverse_eq_all (Y : Fin B → List I → K) :
    runReverse N mark c P Y = reverseAll N mark a b c.E c.C c.pos Y := by
  simp only [runReverse,backward_batch_eq N mark c P h]
  rfl

end ThinMatmul.SignedPacket
