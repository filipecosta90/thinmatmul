import StraightOrders
import VectorBranchActual

namespace ThinMatmul.Aspect.Scale
open SmoothOrders (Reserved needed lengthAt)
open SingleRun (Lists columns radix price)
open PackedHistory (Batch)
open Population (ell r)
open IntegralAlgebra
open IntegralAlgebra.BodyColumns (Ready width)
open IntegralAlgebra.BodyColumns.Ready (Room)
noncomputable section
variable {n m D H p b : ℕ} {gs : Lists} {w : needed n gs → ℕ}
  (hn : 513 ≤ n) (hd : n*r n*ell n ≤ D) (groups : Brief n gs)
  (res : Reserved n H (lengthAt n gs) p m w)
  {l : List Batch} (hl : l ∈ gs)

include hn hd groups in
theorem cap (i : Fin 3) (j : ℕ) (hj : j < columns (radix n) l) :
    (padded_group res l hl).P i j ≤ width D := by
  have bound := (cap_call hn groups (call_length hl i hj)).1
  refine le_trans ((padded_group res l hl).cap _ _ hj) ?_
  have sc : n*ell n^2 ≤ D := by
    rw [sq,← Nat.mul_assoc]
    exact le_trans (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ (SingleRun.ell_le_r n))) hd
  have step := le_trans bound (Nat.pow_le_pow_right (by decide : 0 < 2)
    (show 1000*n*(ell n)^2 ≤ 1000*D by rw [Nat.mul_assoc]; exact Nat.mul_le_mul_left _ sc))
  unfold PackedReserve.reserve PackedReserve.bar width
  rw [Nat.pow_succ 2 (1000*D)]
  have := Nat.div_le_self (SingleRun.out n l i j) (n^20)
  omega

include hn hd groups in
theorem actual (size : m ≤ 2^b) :
    Ready res.1 (width D) b (padded_group res l hl).P (columns (radix n) l)
      (padded_group res l hl).q where
  sized := size
  pos i j h := by
    obtain ⟨x,y⟩ := SingleRun.positive n l i j
    refine lt_of_lt_of_le ?_ ((padded_group res l hl).room i j h)
    unfold SingleRun.out PackedRestriction.plus
    omega
  cap := cap hn hd groups res hl
  roots i j h := by
    simp only [padded_group,table,dite_eq_left h,digits]
    exact ⟨_,rfl⟩
  inv _ _ _ := rfl

theorem columnRoom : Room (SingleRun.left n l) (SingleRun.right n l) (padded_group res l hl).P
    (columns (radix n) l) :=
  ⟨SingleRun.positive n l,(padded_group res l hl).room⟩


end
end ThinMatmul.Aspect.Scale
