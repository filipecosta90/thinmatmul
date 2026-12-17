import ThinMatmul.Padding

/-! Proposition 2.1. One explicit bilinear circuit and its two costs. -/

namespace ThinMatmul
open Lean.Grind

universe u

namespace TwoColumns
open Padding
variable {n : Nat}

abbrev Wire (n : Nat) := (Bool × Block.Call) × Joint.Gate (side n)

def call (n : Nat) (q : Bool × Block.Call) :=
  (block n q.1).joint q.2

def wire (n : Nat) (b : Bool) (c : Block.Call) (g : Joint.Gate (side n)) : Wire n :=
  ((b,c),g)

/-- One batch of six calls, followed by a purely linear decoding. -/
def circuit (n : Nat) : Circuit (Square n) (Columns n) (Columns n) where
  Wire := Wire n
  gates := (Schedule.bits.pair Block.calls).pair (Joint.gates (side n))
  outputs := (Schedule.fin n).pair Schedule.bits
  left i := (call n i.1).left i.2
  right i := (call n i.1).right i.2
  decode o := Block.decode (wire n (half o.1)) (position o.1) o.2

theorem correct {K : Type u} [CommRing K] (M : Square n → K) (V : Columns n → K) :
    (circuit n).eval M V = matmulTwo M V := by
  funext o
  let p := fun g : Wire n => ((call n g.1).left g.2).eval M *
    ((call n g.1).right g.2).eval V
  have h := Block.decode_eval (block n (half o.1)) M V
    (wire n (half o.1)) p (fun _ _ => rfl) (position o.1) o.2
  change (Block.decode (wire n (half o.1)) (position o.1) o.2).eval p = _
  rw [h]
  simp only [block, unpad, matrix_eval, vector_eval]
  exact (dot_split (fun j => M (o.1,j)) (fun j => V (j,o.2))).symm

theorem exact_products (n : Nat) :
    (circuit n).products = 6 * (side n * side n + 2 * side n) := by
  simp [circuit, Circuit.products]

theorem products_bound (n : Nat) :
    2 * (circuit n).products ≤ 3*n*n + 33*n := by
  rw [exact_products]
  cases n with
  | zero => exact Nat.le_refl _
  | succ k =>
    have h : 2 * side (k+1) ≤ k + 2 := by unfold side; omega
    have hs := Nat.mul_le_mul h h
    grind

private theorem call_cost (n : Nat) (q : Bool × Block.Call) :
    (Joint.gates (side n)).total (fun g =>
      ((call n q).left g).cost + ((call n q).right g).cost) ≤ 6*(side n * side n) := by
  obtain ⟨b,c⟩ := q
  apply Joint.input_cost
  · intro i j
    cases c <;> simp [call, block, Block.joint, Form.cost]
  · intro i
    cases c <;> simp [call, block, Block.joint]
  · intro i
    cases c <;> simp [call, block, Block.joint]

theorem work_explicit (n : Nat) :
    (circuit n).work ≤ 6 * (side n * side n + 2 * side n) +
      6 * (6 * (side n * side n)) + (n*2) * (4*side n+7) := by
  unfold Circuit.work
  rw [exact_products]
  apply Nat.add_le_add
  · apply Nat.add_le_add_left
    change ((Schedule.bits.pair Block.calls).pair (Joint.gates (side n))).total
      (fun i => ((call n i.1).left i.2).cost + ((call n i.1).right i.2).cost) ≤ _
    rw [Schedule.total_pair]
    simpa using (Schedule.bits.pair Block.calls).total_le _ (call_cost n)
  · change ((Schedule.fin n).pair Schedule.bits).total
      (fun o => (Block.decode (wire n (half o.1)) (position o.1) o.2).cost) ≤ _
    simpa using ((Schedule.fin n).pair Schedule.bits).total_le _
      (fun o => Block.decode_cost (wire n (half o.1)) (position o.1) o.2)

theorem work_bound (n : Nat) : (circuit n).work ≤ 76*n*n := by
  have h : side n ≤ n := by unfold side; omega
  have hs := Nat.mul_le_mul h h
  have hn : n ≤ n*n := by
    cases n with
    | zero => exact Nat.le_refl _
    | succ k => exact Nat.le_mul_of_pos_right _ (Nat.succ_pos _)
  have hm := Nat.mul_le_mul_left n h
  apply Nat.le_trans (work_explicit n)
  grind

end TwoColumns

/-- Proposition 2.1 with explicit constants and a single circuit chosen
before the field and all its inputs. -/
theorem two_columns (n : Nat) :
    ∃ C : Circuit (Square n) (Columns n) (Columns n),
      2 * C.products ≤ 3*n*n + 33*n ∧ C.work ≤ 76*n*n ∧
      ∀ {K : Type u} [Field K] (M : Square n → K) (V : Columns n → K),
        C.eval M V = matmulTwo M V := by
  refine ⟨TwoColumns.circuit n, TwoColumns.products_bound n, TwoColumns.work_bound n, ?_⟩
  intro K _ M V
  exact TwoColumns.correct M V

end ThinMatmul
