import ThinMatmul.BlockCost
import ThinMatmul.MarkedRows

/-!
A finite counterpart of Section 3, using the certified packet code.
For a single code (chosen before the inputs) the very same panel list
supplies the answers, product bound and work bound. Constants do not
depend on d, n, v or r.
-/
namespace ThinMatmul.PowerFormula.Seed
open Lean.Grind ThinMatmul.ScanCircuit ThinMatmul.ScanCost ThinMatmul.WeightedRows
open ThinMatmul.PacketRecovery
open ThinMatmul.MarkedRows (Code)

universe u
variable {I J R T O D : Type} {K : Type u} {n v r L c a b d : Nat}
variable (S : Seed K I J R T O) [Lean.Grind.CommRing K] {mode : Mode} (P : Kernel K n v mode)
    [DecidableEq I] [DecidableEq J] [DecidableEq O]
    [DecidableEq R] [DecidableEq T]

def program (code : Code K a b d) (hv : 0 < v) (X : Arrays n I K) (Y : Fin n → List J → K) :=
  S.execute P a b d hv X Y (allBatches S.N S.mark a b code.E code.C code.pos X)

def operations (code : Code K a b d) :=
  S.work P a b d (allCost S.N S.mark a b code.E (n*n))

def overhead (a b L c : Nat) :=
  1600 * (4609*b/a) * L + 3*c + 4*S.wires.length + 2

theorem program_correct (M : Target I J O D) (valid : S.Valid M) (tracked : S.Tracked)
    (plain : S.Plain) (panel : P.Correct) (code : Code K a b d)
    (hv : 0 < v) (hb : 0 < b)
    (X : Arrays n I K) (Y : Fin n → List J → K) (i : Fin n)
    (o : List O) (ho : o ∈ words S.outputs d) :
    S.program P code hv X Y i o =
      sumOn (List.finRange n) (fun j => M.contract (X (flat i j)) (Y j) o) :=
  S.execute_correct P a b d hv X Y _ M valid panel plain
    (fun l => allBatches_correct S.N S.mark a b code.E code.C S.A tracked hb
      code.decode code.pos X l) i o ho

omit [DecidableEq J] [DecidableEq O] [DecidableEq T] in
theorem operations_le (code : Code K a b d) (h : S.Budget a b d n v r L)
    (hcost : P.work ≤ c*(n*n)) :
    S.operations P code ≤ S.overhead a b L c * (S.N.inputs.size^d * (n*n)) := by
  have hr := Nat.lt_of_lt_of_le h.depth h.dr
  have drn := Nat.le_trans h.dr (Nat.le_trans (Nat.le_mul_of_pos_left r hr) h.small)
  have many : d ≤ n*n :=
    Nat.le_trans drn (Nat.le_mul_of_pos_left _ (Nat.lt_of_lt_of_le h.depth drn))
  have hD := (Nat.le_div_iff_mul_le h.ha).mpr code.size
  apply S.work_le P a b d h hcost (s := 1600*(4609*b/a)*L)
  apply Nat.le_trans (allCost_le S.N S.mark a b code.E L 96 (n*n)
    h.positive h.base h.ha (Nat.lt_of_lt_of_le h.ha h.hab) h.ordinary h.gap code.packet
    code.pos code.fit code.small many code.cost)
  have := Nat.mul_le_mul_left (1600*L*S.N.inputs.size^d*(n*n)) hD
  grind

theorem reduction (M : Target I J O D)
    (valid : S.Valid M) (tracked : S.Tracked) (plain : S.Plain)
    (panel : P.Correct) (budget : S.Budget a b d n v r L)
    (hw : P.work ≤ c*(n*n)) (hp : P.products*r ≤ n*n*(r+c)) :
    ∃ (code : Code K a b d) (hv : 0 < v),
      S.operations P code ≤ S.overhead a b L c * (S.N.inputs.size^d * (n*n)) ∧
      S.products P a b d * r ≤ S.N.inputs.size^d * (n*n) * (r+(3*c+2)) ∧
      ∀ (X : Arrays n I K) (Y : Fin n → List J → K) (i : Fin n)
        (o : List O), o ∈ words S.outputs d →
        S.program P code hv X Y i o =
          sumOn (List.finRange n) (fun j => M.contract (X (flat i j)) (Y j) o) := by
  obtain ⟨code⟩ := MarkedRows.construct (K := K) MarkedRows.graphs
    budget.ha budget.hab budget.depth
  have hr := Nat.lt_of_lt_of_le budget.depth budget.dr
  have hv := Nat.lt_of_lt_of_le (Nat.mul_pos hr hr) budget.panel
  exact ⟨code,hv,S.operations_le P code budget hw,
    S.products_le P a b d budget hp, S.program_correct P M valid tracked plain
      panel code hv (Nat.lt_of_lt_of_le budget.ha budget.hab)⟩

end ThinMatmul.PowerFormula.Seed
