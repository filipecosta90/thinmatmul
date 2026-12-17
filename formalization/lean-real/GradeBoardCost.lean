import GradeBoard

/-! The branch cost includes a grade computation for every physical
row. The placement of the row is kept as a separate input here. -/
set_option autoImplicit false
set_option maxHeartbeats 1000000
set_option maxRecDepth 6200
namespace ThinMatmul.IntegralAlgebra.Initial.Replay.GradeMeter
open BlockVariance
open SpareCopies ReaderPolicy WindowPower
open ChainRows.Prefix.Machine
open ChainRows.Prefix.Machine.Space
variable {n m h r τ Q : ℕ} {X J I S U Y : Type} {ms : List Move}

open Cascade.Compile (Poly)

def boardFee (a : ℕ) := 3 + 8*a + rowFee a

theorem board_poly {f : ℕ → ℕ} (a : Poly f) : Poly (fun N => boardFee (f N)) :=
  ((Poly.constant 3).add ((Poly.constant 8).mul a)).add (row_poly a)

theorem placed_charge [DecidableEq S] (s : Schedule S)
    (rows : Schedule (Carrier (h+1) r (I × X)))
    (p : Carrier (h+1) r (I × X) ↪ S) (e : (Tuple ms × J) ≃ X) (i : S)
    (a c : ℕ) (sz : s.size ≤ a) (hh : h+1 ≤ a) (len : r ≤ a) (num : c ≤ a) :
    (board h c (placedRow rows p e i)).fee ≤ boardFee a := by
  have a₀ : 3+8*c ≤ 3+8*a := by omega
  unfold placedRow
  cases (layout rows p).get i with
  | none => exact a₀.trans (Nat.le_add_right _ _)
  | some z =>
    have fit := (tuple_room s e p z).trans sz
    exact Nat.add_le_add a₀ (row_cost a z.1 (describe ms (e.symm z.2.2).1) c hh len num
      ((describe_size ..).le.trans fit))

def maximum (n D w : ℕ) := w + n^31 + 4*D + 8*n^7

theorem board_table [DecidableEq S] (s : Schedule S)
    (rows : Schedule (Carrier (radius n+1) r (I × X)))
    (p : Carrier (radius n+1) r (I × X) ↪ S) (e : (Tuple ms × J) ≃ X)
    (D c : ℕ) (hn : 513 ≤ n) (len : r ≤ 4*D) (num : c ≤ 8*n^7) :
    s.total (fun i => (board (radius n) c (placedRow rows p e i)).fee)
      ≤ s.size * boardFee (maximum n D s.size) := by
  have hx := capacity hn
  exact Schedule.total_le _ _ (fun i => placed_charge s rows p e i _ _ (by unfold maximum;omega)
    (by unfold maximum; omega) (by unfold maximum;omega) (by unfold maximum;omega))

theorem table_poly {n D w : ℕ → ℕ} (a : Poly n) (b : Poly D) (t : Poly w) :
    Poly (fun N => w N * boardFee (maximum (n N) (D N) (w N))) :=
  t.mul (board_poly ((((t.add (a.power 31)).add
    ((Poly.constant 4).mul b)).add ((Poly.constant 8).mul (a.power 7)))))

end ThinMatmul.IntegralAlgebra.Initial.Replay.GradeMeter
