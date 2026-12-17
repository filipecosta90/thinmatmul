import VectorSeed
import PowerPositive

/-! The first scan uses a changing prefix of the initial sparse layers.
The prefix is sliced before reading any table. Input addresses use a
single bounded probe of the placement list. -/
set_option autoImplicit false
set_option cleanup.letToHave false
namespace ThinMatmul.BudgetTransfer.Flat.Data
open Transpose RawPort Layer WindowPower
variable {I x y k m n d C M : ℕ} (a : Data I x y k m)

theorem orig_le_slots : a.j ≤ a.s := by
  have inj : Function.Injective a.place.read := by
    intro i j he
    have eq := (a.agreement _ i).mpr he
    exact Option.some.inj (eq.symm.trans ((a.agreement _ j).mpr rfl))
  simpa using Fintype.card_le_of_injective a.place.read inj

theorem slots_positive (h : a.Valid n d C) (s : Fits I x y k) : 0 < a.s :=
  (a.positive h s).2.1.trans_le a.orig_le_slots

private theorem raw_take (level : ℕ) :
    Flat.read (m:=m) (a.first.take level) = a.X.take level := by
  simp only [X,Flat.read,List.map_take]

def prefixCode (level : ℕ) (small : a.s ≤ M) (_pos : 0 < a.s) :
    RawCode (Unpadded.prefixNet a.layout (a.X.take level)) ((M+1)*128) :=
  let body := RawPort.Vector.rows (m:=m) false (a.first.take level)
  have ok := RawPort.Vector.rows_ok (m:=m) false (a.first.take level)
  { gates := body.1
    src i := (Dense.src (a.place.read i),(i.val+1)*16)
    dst i := (Sparse.bank body.2 i,8)
    cost := (body.1.length+1)*((a.s+1)*128)
    exact := by
      dsimp only [body]
      rw [ok.1,a.raw_take]
      rfl
    src_ok _ := rfl
    dst_ok i := by
      dsimp only [body]
      rw [ok.2,a.raw_take]
      rfl
    bound := by
      dsimp only [body]
      rw [ok.1,a.raw_take]
      exact Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ (Nat.succ_le_succ small))
    src_fee i := by
      have h := i.isLt.trans_le (a.orig_le_slots.trans small)
      dsimp only
      omega
    dst_fee _ := by omega }

end ThinMatmul.BudgetTransfer.Flat.Data
