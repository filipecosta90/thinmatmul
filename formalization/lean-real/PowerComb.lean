import PowerScore
namespace ThinMatmul.BudgetTransfer.Flat
open ShortListScale IntegralPlain SmoothOrders IntegralAlgebra
open Cascade.Compile (Poly)
variable {n q d C t L N : ℕ} {ρ : ℝ}
set_option maxHeartbeats 850000
set_option exponentiation.threshold 4096

def combCap (C N : ℕ) :=
  let cnt := N^3000
  let b := cnt * (N^C*N)+1
  let o := 2*cnt^2 + 5*cnt
  let w := b + ((b+1)*(2*b)+1)*cnt + cnt + 2
  (cnt*(N^C*N) + 4*(cnt*(2*b)) + o) * w^2

theorem combCap_poly (C : ℕ) : Poly (combCap C) := by
  have h := Poly.linear
  have r := h.power 3000
  have x := (h.power C).mul h
  have b := (r.mul x).add (Poly.constant 1)
  have o := ((Poly.constant 2).mul (r.power 2)).add ((Poly.constant 5).mul r)
  have two := (Poly.constant 2).mul b
  have w := ((b.add ((((b.add (Poly.constant 1)).mul two).add (Poly.constant 1)).mul r)).add r).add
    (Poly.constant 2)
  exact (((r.mul x).add ((Poly.constant 4).mul (r.mul two))).add o).mul (w.power 2)

theorem common_limit (hn : 513 ≤ n) (hq : Φ n ≤ q) (room : 2^q ≤ N) :
    (choices n).card ≤ N^3000 ∧ commonBits n ≤ N^3000 ∧ bitCap n C ≤ N^C := by
  obtain ⟨_,cnt,_,_,_,cb⟩ := Aspect.Scale.room_cost hn hq
  have lim : 2^(3000*q) ≤ N^3000 := by
    rw [mul_comm,pow_mul]
    exact Nat.pow_le_pow_left room _
  refine ⟨cnt.trans lim,cb.trans lim,?_⟩
  unfold bitCap
  rw [mul_comm,pow_mul]
  exact Nat.pow_le_pow_left ((Nat.pow_le_pow_right (by decide) hq).trans room) _

theorem Entry.uniform_coefficients (e : Entry n) (ok : e.Valid d C L ρ) (hn : 513 ≤ n)
    (p : WideList.Parameters n (Φ n) q t d) (room : 2^(n*q) ≤ N) :
    e.coefficientFee C t ≤ combCap C N := by
  obtain ⟨sm,ht,_⟩ := guarded_power p room
  obtain ⟨cnt,cb,cap⟩ := common_limit (C:=C) hn p.many sm
  refine (e.coefficient_bound ok hn p ht).trans ?_
  unfold coefficientCap combCap combineBits jointBits multiplierBits fixedOps
  dsimp only
  gcongr

theorem Entry.modulus_le (e : Entry n) (ok : e.Valid d C L ρ) (hn : 513 ≤ n)
    (p : WideList.Parameters n (Φ n) q t d) (j : choices n) :
    (e.cell j).1 ≤ dim n := by
  obtain ⟨a,_,_,_,_,_,eq⟩ := ok.origin
  change e.modulus j ≤ dim n
  rw [eq]
  exact (order_code a hn (by simp) (roots p).1 (roots p).2).2.1 j

end ThinMatmul.BudgetTransfer.Flat
