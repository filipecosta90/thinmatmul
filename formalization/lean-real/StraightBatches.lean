import StraightScan
import StraightRepair

namespace ThinMatmul.Straight
open ScanCircuit PacketRecovery ScanCost CyclicScans WeightedRows
variable {A I J : Type} {r : Bank A} {d B : Nat}
variable [DecidableEq I] [DecidableEq J]
    (N : Transpose.Network Int J I) (mark : I → Bool) (C : Sparse d)

theorem budget_decode : 96*C.w ≤ C.w * (symbols d C.D).size * 2 := by
  have hd := Nat.lt_of_lt_of_le C.pos C.small
  have ample := Nat.le_trans C.ample (Nat.le_mul_of_pos_left C.D hd)
  rw [symbols,Schedule.size_pair,Schedule.size_fin,Schedule.size_fin,Nat.mul_comm 96,Nat.mul_assoc]
  exact Nat.mul_le_mul_left _ (by omega)

theorem one_batch (base : IntegerGates.Plain N.gates)
    (X : A → Fin C.w → List J → Int) (z : r (fun _ => 0)) (h : ∀ i j, r (fun a => X a i j)) :
    Spent r (batchCost C.E (positions N.inputs.entries d).size
      (requested N.outputs.entries mark 1 8 d).length (costStart N mark 1 8 d))
      (fun s => ∀ row ∈ requested N.outputs.entries mark 1 8 d, ∀ j,
        s (fun a => oneBatch N mark 1 8 C.E C.C (X a) row j)) := by
  let loc := positions N.inputs.entries d
  let enc := fun a (p : Position N.inputs.entries d) => C.E.eval (fun i => X a i p.val)
  let data := fun a (i : Symbol d C.D) => PacketRecovery.extend N.inputs.entries d
    (fun p => enc a p i)
  let scanned := fun a (i : Symbol d C.D) => runStart N mark 1 8 d (data a i) i.1.val
  let rows := requested N.outputs.entries mark 1 8 d
  let code := fun row => mask mark 1 8 d row
  let answer := fun a row => decode (C.C (code row)) (code row) (fun i => scanned a i row)
  have first := Spent.each (r:=r) (n:=C.E.cost) loc.entries
    (fun p s => Available s (fun a => enc a p))
    (fun _ _ _ up g i => up (g i))
    (fun _ _ _ up => adder C.E A _ _ (up z) (fun _ => up (h _ _)))
  have second := first.seq (m:=(symbols d C.D).size * costStart N mark 1 8 d)
    (Q:=fun s => ∀ i ∈ (symbols d C.D).entries, Available s (fun a => scanned a i)) (by
      intro s up ent
      refine Spent.each _ _ (fun _ _ _ keep u j => keep (u j)) ?_
      intro i _ q sq
      refine start_ok N mark d base i.1.val A q (fun a => data a i) (sq (up z)) ?_
      intro j
      simp only [data,PacketRecovery.extend]
      split
      · exact sq (ent _ (loc.covers _) i)
      exact sq (up z))
  rw [batchCost,Nat.mul_assoc rows.length C.w (symbols d C.D).size,
    Nat.mul_assoc rows.length,Nat.mul_assoc C.w]
  refine second.seq ?_
  intro s up hscan
  refine Spent.each rows _ (fun _ _ _ keep u j => keep (u j)) ?_
  intro row hr u su
  obtain ⟨mem,want⟩ := List.mem_filter.mp hr
  have len := ((mem_words _ _ _).mp mem).1
  have cover : cutoff (1*d) (2*8) ≤ (List.range d).countP (code row) := by
    apply (cutoff_le_iff (by decide : 0 < 2*8)).mpr
    unfold code mask
    subst d
    exact word_coverage row mark (by decide) (of_decide_eq_true want)
  have cheap := C.cheap _ cover A u (fun a i => scanned a i row) (su (up z))
    (fun i => su (hscan i ((symbols d C.D).covers _) _))
  refine Spent.relax (n:=96*C.w) (cheap.post ?_) ?_
  · intro v _ avail j
    simp only [oneBatch,tensorRun,run_eq,recover]
    exact avail j
  rw [← Nat.mul_assoc]
  exact budget_decode C

theorem scans (base : IntegerGates.Plain N.gates)
    (X : A → Fin B → List J → Int) (z : r (fun _ => 0)) (h : ∀ i j, r (fun a => X a i j)) :
    Spent r (allCost N mark 1 8 C.E B)
      (fun s => ∀ i row, row ∈ requested N.outputs.entries mark 1 8 d →
        s (fun a => allBatches N mark 1 8 C.E C.C C.pos (X a) i row)) := by
  let all := List.range (cutoff B C.w)
  have cmp := Spent.each (r:=r) (n:=batchCost C.E (positions N.inputs.entries d).size
      (requested N.outputs.entries mark 1 8 d).length (costStart N mark 1 8 d)) all
    (fun k s => ∀ row ∈ requested N.outputs.entries mark 1 8 d, ∀ j,
      s (fun a => oneBatch N mark 1 8 C.E C.C (block (X a) k) row j))
    (fun _ _ _ up g i mem j => up (g i mem j))
    (fun k _ _ up => one_batch N mark C base _ (up z) (by
      intro i j
      simp only [block]
      split <;> first | exact up (h _ _) | exact up z))
  rw [show all.length = cutoff B C.w from List.length_range] at cmp
  refine cmp.post ?_
  intro s _ done i row hr
  simp only [batches_read N mark 1 8 C.E C.C C.pos _ i row hr]
  exact done _ (List.mem_range.mpr (batch_lt C.pos i)) row hr _

end ThinMatmul.Straight
