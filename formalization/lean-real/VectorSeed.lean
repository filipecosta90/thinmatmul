import VectorTree
import FiniteSeed

/-! Generate the vector seed directly from the flat catalogue. Each
row is retrieved by a list probe, followed by four instructions per
edge. The sign of the last bank is shared across the output table.
Algebra values are opaque handles at this stage. -/
set_option autoImplicit false
set_option cleanup.letToHave false
set_option maxHeartbeats 400000
namespace ThinMatmul.RawPort.Vector
open Transpose Layer BudgetTransfer BudgetTransfer.Flat IntegralAlgebra
open GroupedRect.Combine
variable {s m Q r I y k M : ℕ}

def seedFee (M : ℕ) := ((M+1)^3+M+32)*128

private theorem covers {M n : ℕ} (h : n ≤ (M+1)^3+M) :
    (n+1)*112 ≤ seedFee M := by
  unfold seedFee;omega

private theorem lower (M : ℕ) : 104 ≤ seedFee M := by unfold seedFee;omega

private theorem size3 (a : I ≤ M) (b : y ≤ M) (c : k ≤ M) :
    (GroupedRect.Combine.blocks I y k).size ≤ (M+1)^3+M := by
  change ((Schedule.fin I).pair ((Schedule.fin y).pair (Schedule.fin k))).size ≤ _
  simp only [Schedule.size_pair, Schedule.size_fin]
  rw [pow_succ',sq]
  exact (Nat.mul_le_mul (a.trans (Nat.le_succ _))
    (Nat.mul_le_mul (b.trans (Nat.le_succ _)) (c.trans (Nat.le_succ _)))).trans (Nat.le_add_right ..)

def recordRow (b : Bool) (t : Table s (Row (Coeff m) (Fin s) Q)) (i : Fin s) :
    List (Gate (E m) (Dense.Reg (Fin s) (Fin s))) :=
  let x := t.read i
  Gate.clear (Sparse.bank (!b) i) ::
   ((x.main :: x.extra).flatMap fun e =>
      [.clear Dense.tmp,.add Dense.tmp (Sparse.bank b e.1),
       .scale (unpack (m:=m) e.2) Dense.tmp,.add (Sparse.bank (!b) i) Dense.tmp])

theorem recordRow_ok (b : Bool) (t : Table s (Row (Coeff m) (Fin s) Q)) (i : Fin s) :
    recordRow (m:=m) b t i = Sparse.write b (expand (m:=m) ∘ t.read) i := by
  simp only [recordRow,Sparse.write,Sparse.terms,Function.comp_apply,expand,
    List.flatMap_cons,List.flatMap_map]

def rows (b : Bool) (fs : Code m s Q) :
    List (Gate (E m) (Dense.Reg (Fin s) (Fin s))) × Bool :=
  match fs with
  | [] => ([],b)
  | t :: ts =>
    let next := rows (!b) ts
    ((List.finRange s).flatMap (recordRow (m:=m) b t) ++ next.1, next.2)

theorem rows_ok (b : Bool) (fs : Code m s Q) :
    (rows (m:=m) b fs).1 = Sparse.code (Schedule.fin s) b (read (m:=m) fs) ∧
    (rows (m:=m) b fs).2 = Sparse.lastBank b (read (m:=m) fs).length := by
  induction fs generalizing b with
  | nil => exact ⟨rfl,rfl⟩
  | cons t ts ih =>
    simp only [rows,funext (recordRow_ok (m:=m) b t),(ih (!b)).1,(ih (!b)).2,Flat.read,List.map_cons,Sparse.code,
      List.length_cons,Sparse.lastBank]
    exact ⟨rfl,trivial⟩

/-- One probe of at most s cells per visited row, with the row's
clear instruction also paying for list generation and for changing
bank. Thus even a layer of one slot pays for its own recursion. -/
def seeded {A : Type} (fs : Code m s Q)
    (src : Table (GroupedRect.Combine.blocks I y k).size (Fin s))
    (dst : Table r A) (pick : A → Fin s) (pr : Read pick 8)
    (hi : 0 < I) (hy : 0 < y) (hk : 0 < k) (hr : 0 < r) (_hs : 0 < s)
    (fi : I ≤ M) (fy : y ≤ M) (fk : k ≤ M) (fr : r ≤ M) (bs : s ≤ M) :
    Program (Sparse.vector (GroupedRect.Combine.blocks I y k) blocks_nd
      (Schedule.fin s) (List.nodup_finRange _) (read (m:=m) fs)
      (get _ src) (fun w => pick (dst.read w))) (seedFee M) :=
  let body := rows (m:=m) false fs
  let inputs := Written.three I y k hi hy hk
  { inputs := inputs.widen (by have := lower M;omega)
    outputs := (Written.ord r hr).widen (by have := lower M;omega)
    code := {
      gates := body.1
      src i :=
        let address := inputs.out.idxOf i
        have lt : address < (GroupedRect.Combine.blocks I y k).size := by
          unfold address
          rw [inputs.ok]
          exact (addr _ i).isLt
        (Dense.src (src.read ⟨address, lt⟩),inputs.cost + (address+1)*24)
      dst j :=
        let value := pr.run (dst.read j)
        (Sparse.bank body.2 value.1,(j.val+1)*16 + value.2)
      cost := (body.1.length+1)*((s+1)*64)
      exact := (rows_ok (m:=m) false fs).1
      src_ok _ := rfl
      dst_ok j := by
        dsimp only [body]
        rw [(rows_ok (m:=m) false fs).2,pr.ok]
        rfl
      bound := by
        dsimp only [body]
        rw [(rows_ok (m:=m) false fs).1]
        exact Nat.mul_le_mul_left _ (by unfold seedFee;omega)
      src_fee i := by
        dsimp only
        rw [inputs.ok]
        have bound := covers (size3 fi fy fk)
        have small := inputs.paid
        have le : (GroupedRect.Combine.blocks I y k).entries.idxOf i <
            (GroupedRect.Combine.blocks I y k).size := (addr _ i).isLt
        omega
      dst_fee i := by
        have pay := pr.fee (dst.read i)
        have small := i.isLt
        dsimp only [seedFee]
        omega } }

end ThinMatmul.RawPort.Vector
