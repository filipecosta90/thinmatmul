import ThinMatmul.DigitMaps
import ThinMatmul.PanelSchedule

/-!
A finite reduction in Section 3, combining the actual panel schedule,
expansion, digitwise linear maps and scans on the first argument.
The hypotheses describe the two small bilinear circuits before lifting.
-/
namespace ThinMatmul.PowerFormula
open Lean.Grind ThinMatmul.ScanCircuit ThinMatmul.ScanCost ThinMatmul.WeightedRows
open ThinMatmul.PacketRecovery

universe u
variable {I J R T O D : Type} {K : Type u} {n v : Nat}

/-- Row-major indexing of the n² independent block entries. -/
def flat (i j : Fin n) : Fin (n*n) :=
  ⟨i.val*n + j.val, Nat.lt_of_lt_of_le (Nat.add_lt_add_left j.isLt _)
    (by rw [← Nat.succ_mul]; exact Nat.mul_le_mul_right _ i.isLt)⟩

def readRow (k : Fin (n*n)) : Fin n :=
  ⟨k.val / n, (Nat.div_lt_iff_lt_mul (by
    have := k.isLt; by_cases h : n = 0
    · simp [h] at this
    · omega)).mpr k.isLt⟩

def readCol (k : Fin (n*n)) : Fin n :=
  ⟨k.val % n, Nat.mod_lt _ (readRow k).pos⟩

@[simp] theorem row_flat (i j : Fin n) : readRow (flat i j) = i := by
  apply Fin.ext
  simp only [readRow, flat]
  rw [Nat.add_comm, Nat.add_mul_div_right _ _ j.pos, Nat.div_eq_of_lt j.isLt, Nat.zero_add]

@[simp] theorem col_flat (i j : Fin n) : readCol (flat i j) = j := by
  apply Fin.ext
  simp only [readCol, flat, Nat.add_comm (i.val*n), Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt j.isLt]

namespace Seed
variable (S : Seed K I J R T O) [Lean.Grind.CommRing K] {mode : Mode} (P : Kernel K n v mode)
    (a b d : Nat) (hv : 0 < v)
variable [DecidableEq I] [DecidableEq J] [DecidableEq O]
    [DecidableEq R] [DecidableEq T]

def Tracked := ∀ x r, S.N.eval x r = ScanCircuit.dot S.N.inputs.entries S.A r x

abbrev Arrays (n : Nat) (I : Type) (K : Type u) := Fin (n*n) → List I → K

variable (X : Arrays n I K) (Y : Fin n → List J → K) (scan : Arrays n R K)

def Readable := ∀ l r, r.length = d → cutoff (a*d) b ≤ r.countP S.mark →
  scan l r = tensor S.N.inputs.entries S.A r (X l)

/-- The weights depend only on the seed and the requested address.
They are fixed circuit constants. A multiplication by such a weight is
charged once per prepared scalar, even when the weight is one. -/
def applyPanels :=
  let matrices := fun k (i j : Fin n) => value (X (flat i j)) (scan (flat i j)) k
  let vectors := tabFin (fun _ => 0) (fun (j : Fin n) =>
    DigitMap.run S.wires S.inputs S.B d (Y j))
  let prepare := tabulate (S.requests a b d) (fun _ => 0) (fun q =>
    let w := S.weight (q.1.map S.choose) q.2
    tabFin 0 (fun j => w * vectors j q.1))
  P.dispatch Prod.snd (S.requests a b d) (S.pool a b d) hv matrices prepare

def gathered :=
  let table := S.applyPanels P a b d hv X Y scan
  tabFin (fun _ => 0) (fun (i : Fin n) =>
    tabulate (words S.wires d) 0 (fun t =>
      sumOn (S.pieces a b d (t.map S.choose)) (fun k => table (t,k) i)))

def execute :=
  let sums := S.gathered P a b d hv X Y scan
  tabFin (fun _ => 0) (fun i => DigitMap.run S.outputs S.wires S.C d (sums i))

omit [DecidableEq O] in
theorem gathered_correct (hP : P.Correct) (plain : S.Plain)
    (hscan : S.Readable a b d X scan) (i : Fin n) (t : List T)
    (ht : t ∈ words S.wires d) :
    S.gathered P a b d hv X Y scan i t =
    sumOn (List.finRange n) (fun j =>
      tensor S.N.inputs.entries S.A (t.map S.choose) (X (flat i j)) *
      tensor S.inputs S.B t (Y j)) := by
  have hlen : (t.map S.choose).length = d := by
    rw [List.length_map, ((mem_words _ _ _).mp ht).1]
  let pieces := S.pieces a b d (t.map S.choose)
  let F := fun k (j : Fin n) => S.weight (t.map S.choose) k *
      value (X (flat i j)) (scan (flat i j)) k * tensor S.inputs S.B t (Y j)
  have eq : S.gathered P a b d hv X Y scan i t =
      sumOn pieces (fun k => sumOn (List.finRange n) (F k)) := by
    unfold gathered
    rw [tabFin_eq, tabulate_mem _ _ _ _ ht]
    apply congrArg List.sum
    apply List.map_congr_left
    intro k hk
    have mem : (t,k) ∈ S.requests a b d :=
      List.mem_flatMap.mpr ⟨t, ht, List.mem_map.mpr ⟨k, hk, rfl⟩⟩
    dsimp only [applyPanels]
    rw [P.dispatch_correct Prod.snd (S.requests a b d) (S.pool a b d) hv _ _ hP (t,k) mem
       (S.pieces_mem hlen hk) i]
    simp only [tabFin_eq, tabulate_mem _ _ _ _ mem, DigitMap.run_correct _ _ _ _ _ _ ht]
    apply congrArg (sumOn _)
    funext j
    unfold F
    grind
  rw [eq, packet_swap F]
  apply congrArg (sumOn _)
  funext j
  rw [← S.pieces_eval plain _ _ (hscan (flat i j)) _ hlen]
  have mul := sumOn_mul pieces (tensor S.inputs S.B t (Y j))
      (fun k => S.weight (t.map S.choose) k * value (X (flat i j)) (scan (flat i j)) k)
  rw [CommSemiring.mul_comm _ (tensor S.inputs S.B t (Y j)), ← mul]
  apply congrArg (sumOn _)
  funext k
  unfold F
  grind

theorem execute_correct (M : Target I J O D) (valid : S.Valid M)
    (hP : P.Correct) (plain : S.Plain) (hscan : S.Readable a b d X scan)
    (i : Fin n) (o : List O) (ho : o ∈ words S.outputs d) :
    S.execute P a b d hv X Y scan i o =
      sumOn (List.finRange n) (fun j => M.contract (X (flat i j)) (Y j) o) := by
  unfold execute
  rw [tabFin_eq, DigitMap.run_correct _ _ _ _ _ _ ho, ← S.block_correct M valid]
  rw [tensor_expansion, tensor_expansion, ((mem_words _ _ _).mp ho).1]
  unfold sumOn
  apply congrArg List.sum
  apply List.map_congr_left
  intro t ht
  simp only [S.gathered_correct P a b d hv X Y scan hP plain hscan i t ht]
  rfl
end Seed
end ThinMatmul.PowerFormula
