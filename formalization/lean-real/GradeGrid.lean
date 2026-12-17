import GradeRunParts
import PrintGrid

/-! Include the normalization step and count every column transform,
using its actual multiplicity and actual number of addresses. -/
set_option autoImplicit false
set_option maxHeartbeats 1400000
set_option maxRecDepth 7200
namespace ThinMatmul.IntegralAlgebra.Initial.Replay.GradeMeter
open ColumnX Layer SpareCopies
open Population (ell)
variable {m n D N b : ℕ} {hm : 0 < m} {B : Type}
open PackedRestriction (Wire Dimensions wires wires_nd positions)
open PackedReserve (Within embed embed_inj wires_all)
open BodyColumns (Ready Grid hit)
open BodyColumns.Ready (Room valid)
open PackedFourier (Table)
variable {P A L R : Dimensions} {d C c : ℕ} {q : Table (K hm) P d}




def gridPrice (n D F N : ℕ) :=
  (F + 2*(D*ell n^2)) * price n N.log2 + 1

def gridRun (n D b : ℕ) (l : List (ColumnX.Axis hm)) (k : ℕ) : Bill (List Fraction) :=
  let vs := program n D (BlockVariance.parts (D*ell n^2) l) b
  let u := group (radius n) k vs
  ⟨u.out ++ [zero],u.fee + 1⟩

theorem grid_paid (s : Supply hm n P d q) (r : Ready hm C c P d q)
    (room : Room A L P d) (cap : Within d P R) (hn : 513 ≤ n) (hu : D ≤ n^5) (small : m ≤ 2^SmoothOrders.commonBits n)
    (pos : 0 < D) (bits : SmoothOrders.commonBits n*d ≤ n^29)
    (e : B ≃ Fin b) (src dst : GridAddr B n D R d ↪ Fin N)
    (enough : b*padded n D*(wires R d).length ≤ N) (i : Fin N) :
    let y := gridRun n D b (s.left r room).fs i.val
    y.out.map Fraction.read =
        grades (compileGrid s r room cap hn hu small pos bits e src dst enough).val i ∧
      y.fee ≤ gridPrice n D (ColumnX.factors P d) N := by
  let a := s.left r room
  let p := runParts a.fs hn hu small pos a.tests a.good
  have fit : b*padded n D*volume a.fs ≤ N := by
    rw [a.volume_eq (wires P d) (wires_nd ..) (wires_all P d)]
    exact (Nat.mul_le_mul_left _ (wires_le cap)).trans enough
  have eq := partition_price a.fs hn hu small pos a.tests a.good e
    (gridPort cap src a.source) (gridPort cap dst a.target) fit i
  have le : p.1 ≤ ColumnX.factors P d + 2*(D*ell n^2) := by
    have big := Nat.mul_pos pos (Nat.pow_pos (Population.ell_pos n) (n:=2))
    have y := (Nat.le_mul_of_pos_right _ big).trans p.2.property
    exact y.trans (Nat.add_le_add_right a.len.le _)
  refine ⟨?_,Nat.add_le_add_right (eq.2.trans (Nat.mul_le_mul_right _ le)) 1⟩
  simp only [gridRun,compileGrid,seq,List.map_append,List.map_cons,List.map_nil,zero_value]
  rw [eq.1]
  rfl

end ThinMatmul.IntegralAlgebra.Initial.Replay.GradeMeter
