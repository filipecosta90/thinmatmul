import TiltDirectBudget

/-! Scalar charges of the positive-tilt source, before the common
coordinate projection. Each sublist sum is bounded independently. -/
set_option autoImplicit false
set_option maxHeartbeats 1200000
set_option maxRecDepth 6100
set_option exponentiation.threshold 4096
namespace ThinMatmul.BudgetTransfer.Flat
open ShortListScale IntegralPlain SmoothOrders IntegralAlgebra RawPort Cascade.Compile
variable {I x y k m n q t d C M u v D N L : ℕ} {ρ : ℝ}

theorem Entry.direct_modulus_le (e : Entry n) (h : e.WideValid d C L M ρ)
    (hn : 513 ≤ n) (hm : M^2 ≤ n) (p : WideList.Parameters n (Φ n) q t d) (j : choices n) :
    (e.cell j).1 ≤ dim n := by
  obtain ⟨a,_,_,_,_,_,eq⟩ := h.origin
  change e.modulus j ≤ dim n
  rw [eq]
  exact (order_code a hn hm (roots p).1 (roots p).2).2.1 j

def scaleLimit (C N : ℕ) := Scales.fee (N^3000) (N^(sourceDegree 0 C))

theorem scaleLimit_poly (C : ℕ) : Poly (scaleLimit C) := by
  have a := Poly.linear.power 3000
  have b := Poly.linear.power (sourceDegree 0 C)
  exact (a.mul (a.mul ((Poly.constant 2).mul a))).mul
    ((((b.add (Poly.constant 1)).add a).add (Poly.constant 1)).power 2)

namespace Data
variable (a : Data I x y k m)
  (hn : 513 ≤ n) (hm : M^2 ≤ n) (pos : 1 ≤ M)
  (p : WideList.Parameters n (Φ n) q t d) (s : Fits I x y k) (h : a.WideValid n d C M)
  (room : q ≤ u*v)

theorem direct_safe (sm : m ≤ dim n) :
    let G := ((a.wideSourceCode hn hm pos p s h).2 u v room).1
    Scales.safe n G.first.gates ∧ Scales.safe n G.right.gates ∧ Scales.safe n G.decode.gates := by
  intro G
  have rank := (rank_bound h.hm).trans sm
  exact ⟨Scales.all rank _, Scales.all rank _, Scales.all rank _⟩

theorem direct_scales (size : m ≤ dim n) (sm : 2^q ≤ N) :
    Scales.stream n (((a.wideSourceCode hn hm pos p s h).2 u v room).1) ≤
      BudgetTransfer.emittedSize (a.wideSourceCode hn hm pos p s h) room * scaleLimit C N := by
  have lim : 2^(3000*q) ≤ N^3000 := by
    rw [mul_comm,pow_mul]
    exact Nat.pow_le_pow_left sm _
  have dm := (Aspect.Scale.room_cost hn p.many).2.2.1
  have cb := (common_limit (C:=C) hn p.many sm).2.1
  have hr := (rank_bound h.hm).trans (size.trans (dm.trans lim))
  have nx : 0 < N := (Nat.two_pow_pos _).trans_le sm
  have inc : N^⌈overhead C⌉₊ ≤ N^(sourceDegree 0 C) :=
    Nat.pow_le_pow_right nx (by rw [sourceDegree_eq];omega)
  have hx := (Scales.scalar_bound C ((Nat.pow_le_pow_right (by decide) p.many).trans sm)).trans inc
  have hy := (Scales.scalar_bound C sm).trans inc
  let G := (a.wideSourceCode hn hm pos p s h).2 u v room
  exact Scales.stream_le G.1 G.2.1 hr cb hx hy

end Data
end ThinMatmul.BudgetTransfer.Flat
