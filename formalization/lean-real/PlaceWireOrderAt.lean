import PlaceWireStep

/-! Physical points can be enumerated without evaluating the
proof-oriented binomial recursions in the phantom grid dimensions. -/
set_option autoImplicit false
set_option maxHeartbeats 550000
set_option maxRecDepth 6400
namespace ThinMatmul.ChainRows.Prefix.HistoryCost.WireCost
open IntegralAlgebra.ColumnX (grid)
open PackedHistory (Batch History)
open PackedRestriction (points Eval)
open PackedDigit (cross cross_length)
open SingleRun (radix)
open Population (ell)
open ThinMatmul.ChainRows.Prefix.HistoryCost.Mask (inputWidth sliceFee)
open Cascade.Compile (Poly)
variable {n d W I S N : ℕ} {l : List Batch}

def orderAt (n : ℕ) (x : History l) (a : Fin 3) (i : ℕ) : Invoice ℕ :=
  let z := Mask.read (radix n) a i x
  let c := z.value.length
  let e := 40*ell n*c
  let t := dimension n x a i
  let v := 2^e + t.value - 1
  ⟨v + v / n^20, t.bits+z.bits+64*(n+e+40*ell n+12)^3⟩

theorem orderAt_ok (n : ℕ) (x : History l) (a : Fin 3) (i : ℕ) :
    (orderAt n x a i).value = grid n l a i := by
  simp only [orderAt,dimension_eq,Mask.read_eq,PackedHistory.stream_length,
    grid,PackedReserve.reserve,PackedReserve.bar,SingleRun.out,PackedRestriction.plus,
    SingleRun.left,PackedRestriction.sizes,radix,← pow_mul]

def orderPrice (n : ℕ) :=
  let H := inputWidth n (n^6)
  let k := radixFee H (n^6) (n^100)
  k+k+64*(n+H+12)^3

theorem orderAt_le (x : History l) (a : Fin 3) (i : ℕ)
    (hl : l.length ≤ n^6) (hs : mass l ≤ n^100) :
    (orderAt n x a i).bits ≤ orderPrice n := by
  have t := Mask.read_le (SingleRun.radix_size n).1 (Mask.radix_fit n (n^6)) x a i hs
  have ct : (Mask.read (radix n) a i x).value.length ≤ n^6 := by
    rw [Mask.read_eq,PackedHistory.stream_length]
    exact List.countP_le_length.trans hl
  have m := Nat.mul_le_mul_left (40*ell n) ct
  apply Nat.add_le_add (Nat.add_le_add (dimension_fee n x a i hl hs)
    ((t.trans (Nat.add_le_add_right (Nat.mul_le_mul_right _ hl) 1)).trans (Nat.le_add_right ..)))
  exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by unfold inputWidth;omega) _)


end ThinMatmul.ChainRows.Prefix.HistoryCost.WireCost
