import MeshOrders

/-! Resolve every modulus and every transform order requested by a
mesh itinerary. Price each of the three simultaneous vector tables
and the tower data for this particular modulus. -/
set_option autoImplicit false
set_option maxHeartbeats 1400000
set_option maxRecDepth 5500
set_option cleanup.letToHave false
namespace ThinMatmul.Aspect.Mesh.Trace
open Scale SmoothOrders ShortListScale IntegralAlgebra IntegralPlain
open Cascade.Compile (Poly)
variable {A n d C : ℕ} {z : Size}
variable (u : Itinerary z C A n d) (hn : 513 ≤ n) (hd : Φ n ≤ d)
attribute [local csimp] Engine.amount_eq Engine.stretch_eq

def station (j : choices n) :=
  (gather u (room u hn hd) j).2 + source (Engine.scripts u hn hd j) n

def stations := ((indices n).map (station u hn hd)).sum

theorem count {N : ℕ} (p : Room C n d N) : (indices n).length ≤ N := by
  simpa [indices] using p.count

theorem stations_poly :
    ∃ k : ℕ, ∀ {z : Size} {C A n d : ℕ} (u : Itinerary z C A n d)
      (hn : 513 ≤ n) (hd : Φ n ≤ d),
      stations u hn hd ≤ (fuel C n d + 2)^k := by
  obtain ⟨t,setup⟩ := Digits.setup_poly
  have last := (Poly.linear.add (Poly.constant 2)).power t
  have bound := Poly.linear.mul (primeCap_poly.add (((cap_poly.add cap_poly).add cap_poly).add last))
  obtain ⟨k,H⟩ := bound
  refine ⟨k,?_⟩
  intro z C A n d u hn hd
  let p := room u hn hd
  refine le_trans ?_ (H (fuel C n d))
  unfold stations
  refine le_trans (Cascade.Compile.sum_bounded _ _ ?_) (Nat.mul_le_mul_right _ (count p))
  intro i _
  refine Nat.add_le_add (gather_le u p i) ?_
  have cap := (p.selected u i).2
  refine (source_bound (Engine.scripts u hn hd i) p.v_le cap p.bits_le p.q_le).trans ?_
  refine Nat.add_le_add le_rfl ((setup _).trans ?_)
  exact Nat.pow_le_pow_left (Nat.add_le_add_right cap 2) t

end ThinMatmul.Aspect.Mesh.Trace
