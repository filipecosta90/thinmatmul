import TiltMeshPlay

/-! Compile a finite itinerary, including its root transforms, sparse readers,
column passes, terminal restrictions, and signed integer projection. -/
set_option autoImplicit false
set_option maxHeartbeats 1400000
set_option maxRecDepth 5300
set_option cleanup.letToHave false
namespace ThinMatmul.Aspect.Scale
open SmoothOrders SingleRun IntegralPlain IntegralList GroupedCopies ShortListScale
open Population (ell ell_lower ell_pos)
open GroupedRect.Combine (Batch)
namespace Engine
variable {n I x y k C d : ℕ} {gs : Lists}
local instance : DecidableEq (Target I x y k).X :=
  inferInstanceAs (DecidableEq (GroupedRect.Combine.Block I x y))

open IntegralAlgebra ChainRows
open Loan (trace)
attribute [local csimp] Runtime.updates refund_eq withdraw_eq balance_eq
  seed_eq capital_eq index_eq amount_eq stretch_eq dataSpace_eq

attribute [local instance] dec₁ dec₂ dec₃
variable {s : Size} {A : ℕ} (u : Itinerary s C A n d)
  (hn : 513 ≤ n) (hd : Φ n ≤ d)

def scripts : Deck u hn := by
  intro j
  let R := (orders hn u.brief).1 j
  have small := (orders hn u.brief).2.1 j
  have bits : moduli n (trace u.ts) j ≤ 2^(n^29) :=
    small.trans (Nat.pow_le_pow_right (by decide) ((Initial.common_bits hn).trans
      (Nat.pow_le_pow_right (by omega) (by decide : 4 ≤ 29))))
  refine sheet u hn hd R small ?_
  intro t bs V U W g pos hl J fit ok
  exact activePlayed hn (by rw [Nat.mul_assoc];exact hd) u.brief R g pos hl bits
    (arena R.1 (resources C n d)) rfl le_rfl fit ok

def compiler : Independent s C ((A:ℝ)+3*C+100000) n d :=
  unit u hn hd (scripts u hn hd)

def circuit : Straight.Sim u.num (u.width .y) (u.width .z) (u.width .x) :=
  produce u hn (scripts u hn hd)

theorem circuit_spec : (circuit u hn hd).SimCorrect ∧
    (circuit u hn hd).work ≤ resources C n d * expense d^20 :=
  produce_spec u hn hd _

end Engine
end ThinMatmul.Aspect.Scale
