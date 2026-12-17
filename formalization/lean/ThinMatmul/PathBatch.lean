import ThinMatmul.MergeBatchHeight

/-! Expand each term into its list of paths without reconstructing either
vector map. A path reads its parent product port with a scalar weight.
At decoding, transposition sums all aliases of a parent port. -/
namespace ThinMatmul.PathBatch
open Lean.Grind ScanCircuit MultiTensor GroupedRect Transpose
universe w
variable {K : Type w} [CommRing K] {I O : Type} {r s : Nat}

def diagonal (c : Fin s → K) : Network K (Fin s) (Fin s) where
  Reg := Fin s
  eqReg := inferInstance
  regs := Schedule.fin s
  distinct := List.nodup_finRange _
  inputs := Schedule.fin s
  outputs := Schedule.fin s
  inDistinct := List.nodup_finRange _
  outDistinct := List.nodup_finRange _
  input := id
  output := id
  gates := (List.finRange s).map (fun i => .scale (c i) i)

theorem diagonal_run (c : Fin s → K) (l : List (Fin s)) (nd : l.Nodup)
    (x : Fin s → K) (j : Fin s) :
    ((l.map (fun i => Gate.scale (c i) i)).foldl Gate.run x) j =
        if j ∈ l then c j * x j else x j := by
  induction l generalizing x with
  | nil => simp
  | cons i l ih =>
    rw [List.map_cons,List.foldl_cons,ih (List.nodup_cons.mp nd).2]
    by_cases h : j = i
    · subst j; simp [Gate.run,put,(List.nodup_cons.mp nd).1]
    · simp [Gate.run,put,h]

theorem diagonal_apply (c : Fin s → K) (x : Fin s → K) (j : Fin s) :
    (diagonal c).eval x j = c j * x j := by
  let l := List.finRange s
  have nd : l.Nodup := List.nodup_finRange _
  change ((l.map (fun i => Gate.scale (c i) i)).foldl Gate.run (scatter id x l)) j = _
  rw [diagonal_run c _ nd,ite_eq_left (List.mem_finRange j),scatter_at (Schedule.fin s) nd]
  refine congrArg (c j * ·) (Eq.trans ?_ (pick _ nd j (List.mem_finRange _) x))
  exact congr_sum _ (fun _ _ => CommSemiring.mul_comm ..)

omit [CommRing K] in
theorem diagonal_cost (c : Fin s → K) : (diagonal c).cost = 2*s := by
  have aux (l : List (Fin s)) :
      ((l.map (fun i => Gate.scale (c i) i)).map Gate.cost).sum = l.length := by
    induction l with
    | nil => rfl
    | cons i l ih =>
      rw [List.map_cons,List.map_cons,List.sum_cons,ih,List.length_cons,Nat.add_comm]; rfl
  simp only [Network.cost,diagonal,aux,Schedule.size_fin,List.length_finRange]
  omega

variable (C : Network K I (Fin r)) (D : Network K (Fin r) O) (p : Fin s → Fin r)
  (c : Fin s → K)

def right : Network K I (Fin s) :=
  Link.link (Bank.ports C (Schedule.fin s) (List.nodup_finRange _) p) (diagonal c)

def decode : Network K (Fin s) O :=
  (Bank.ports D.transpose (Schedule.fin s) (List.nodup_finRange _) p).transpose

omit [CommRing K] in
theorem cost : (right C p c).cost = C.cost + 2*s ∧ (decode D p).cost + r = D.cost + s := by
  constructor
  · rw [right,Link.cost,diagonal_cost]; rfl
  · let V := Bank.ports D.transpose (Schedule.fin s) (List.nodup_finRange _) p
    have vin : V.inputs.size = D.outputs.size := rfl
    have vout : V.outputs.size = s := Schedule.size_fin _
    have vc : V.cost = D.transpose.cost := rfl
    have dn : D.inputs.size = r := (MergeBatch.size_eq _ (Schedule.fin r) D.inDistinct
      (List.nodup_finRange _)).trans (Schedule.size_fin _)
    have old := D.cost_transpose
    have new := V.cost_transpose
    change V.transpose.cost + r = _
    omega

theorem right_eval (X : I → K) (j : Fin s) : (right C p c).eval X j = c j * C.eval X (p j) := by
  rw [right,Link.eval,diagonal_apply]
  rfl

theorem decode_eval (X : Fin s → K) (o : O) : (decode D p).eval X o =
    sumOn (List.finRange s) (fun j => D.eval (basis (p j)) o * X j) := by
  classical
  rw [decode,Network.transpose_apply]
  apply congr_sum
  intro j _
  change D.transpose.eval (basis o) (p j) * X j = _
  rw [Network.transpose_entry]

section
variable {rows : List I}

theorem equations (A : Fin r → I → K) (B : Fin r → O → K)
    (C : Network K I (Fin r)) (D : Network K (Fin r) O)
    (right_ok : ∀ X j, C.eval X j = sumOn rows (fun y => A j y * X y))
    (decode_ok : ∀ X o, D.eval X o = sumOn (List.finRange r) (fun j => B j o * X j))
    (p : Fin s → Fin r) (c : Fin s → K) :
    (∀ X j, (right C p c).eval X j = sumOn rows (fun y => c j * A (p j) y * X y)) ∧
    (∀ X o, (decode D p).eval X o = sumOn (List.finRange s) (fun j => B (p j) o * X j)) := by
  constructor
  · intro X j
    simp only [right_eval,right_ok,mul_sum,Semiring.mul_assoc]
  · intro X o
    rw [decode_eval]
    apply congr_sum
    intro j _
    rw [decode_ok]
    have h := pairing_basis (Schedule.fin r) (List.nodup_finRange _) (p j) (fun t => B t o)
    rw [pairing_swap] at h
    exact congrArg (· * X j) h

/-- Path expansion needs no assumption on the first map. Both vector
networks read the original ports, with total extra cost at most 3s. -/
theorem expand (A : Fin r → I → K) (B : Fin r → O → K)
    (C : Network K I (Fin r)) (D : Network K (Fin r) O)
    (right_ok : ∀ X j, C.eval X j = sumOn rows (fun y => A j y * X y))
    (decode_ok : ∀ X o, D.eval X o = sumOn (List.finRange r) (fun j => B j o * X j))
    (p : Fin s → Fin r) (c : Fin s → K) :
    ∃ (V : Network K I (Fin s)) (W : Network K (Fin s) O),
      V.cost = C.cost + 2*s ∧ W.cost + r = D.cost + s ∧
      (∀ X j, V.eval X j = sumOn rows (fun y => c j * A (p j) y * X y)) ∧
      (∀ X o, W.eval X o = sumOn (List.finRange s) (fun j => B (p j) o * X j)) := by
  obtain ⟨a,b⟩ := cost C D p c
  exact ⟨right C p c,decode D p,a,b,equations A B C D right_ok decode_ok p c⟩

end
end ThinMatmul.PathBatch

namespace ThinMatmul.PathBatch
open ScanCircuit GroupedRect Transpose IntegerGates
variable {I O : Type} {r s l t : Nat} {rows : List I}

theorem heights (C : Network Int I (Fin r)) (D : Network Int (Fin r) O)
    (p : Fin s → Fin r) (c : Fin s → Int) (hc : Bounded C.gates l) (hd : Bounded D.gates t)
    (limit : ∀ j, (c j).natAbs ≤ 2^l) :
    Bounded (right C p c).gates l ∧ Bounded (decode D p).gates t := by
  constructor
  · refine MergeBatchHeight.link (Bank.ports C (Schedule.fin s) (List.nodup_finRange _) p)
        (diagonal c) hc ?_
    intro k i hi
    obtain ⟨j,_,h⟩ := List.mem_map.mp hi
    cases h
    exact limit i
  · exact MergeBatchHeight.trans (Bank.ports D.transpose (Schedule.fin s)
      (List.nodup_finRange _) p) (MergeBatchHeight.trans D hd)

theorem bounded (A : Fin r → I → Int) (B : Fin r → O → Int)
    (C : Network Int I (Fin r)) (D : Network Int (Fin r) O)
    (right_ok : ∀ X j, C.eval X j = sumOn rows (fun y => A j y * X y))
    (decode_ok : ∀ X o, D.eval X o = sumOn (List.finRange r) (fun j => B j o * X j))
    (p : Fin s → Fin r) (c : Fin s → Int) (hc : Bounded C.gates l) (hd : Bounded D.gates t)
    (limit : ∀ j, (c j).natAbs ≤ 2^l) :
    ∃ (V : Network Int I (Fin s)) (W : Network Int (Fin s) O),
      Bounded V.gates l ∧ Bounded W.gates t ∧
      V.cost = C.cost + 2*s ∧ W.cost + r = D.cost + s ∧
      (∀ X j, V.eval X j = sumOn rows (fun y => c j * A (p j) y * X y)) ∧
      (∀ X o, W.eval X o = sumOn (List.finRange s) (fun j => B (p j) o * X j)) := by
  obtain ⟨a,b⟩ := cost C D p c
  obtain ⟨h,g⟩ := heights C D p c hc hd limit
  exact ⟨right C p c,decode D p,h,g,a,b,equations A B C D right_ok decode_ok p c⟩

end ThinMatmul.PathBatch
