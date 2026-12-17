import RamFlatGrowth

/-! Cost of the routing pass on the concrete stage. Each key fetch
may traverse the complete list of keys and the entire old wire list.
The charge includes an extra linear factor for this work and another
for operating on the bounded numerical fields. -/
namespace ThinMatmul.WordRAM.Flat
open Straight
open ScanCost (cutoff cutoff_le_iff)
variable {I x y k r e a b c d u v N M : ℕ}
set_option exponentiation.threshold 262144

namespace Frame
variable (L : Frame I x y k r e u v) (P : MM a b c) [DecidableEq P.W]
    (hp : 0 < P.products) (hi : 0<I) (hx : 0<x) (hk : 0<k) (hu : 0<u) (hv : 0<v)
    (rows : N≤a*x*u) (inner : M≤b*y*v)

def routed : MM N M (c*k) :=
  let T := arrange P hp hi
  let h := span_spec hu hv
  let C := panelCode h.2.1 h.2.2.1 h.1
  (Routes.build (L.plan P T hx hk hu hv) (L.left P T) (L.next P T) (L.out P T hx hk)
    hu h.1 C).cropCode rows inner (Nat.le_refl _)

theorem routed_exact :
    L.routed P hp hi hx hk hu hv rows inner = L.compile P hx hk hp hi hu hv rows inner := by
  simp only [routed,Routes.build_ok]
  rfl

def localScale := P.work + L.size + 1

def routing :=
  let T := arrange P hp hi
  let F := L.plan P T hx hk hu hv
  128*L.localScale P*L.localScale P*Routes.visits F (span u v)

theorem table_size :
    Routes.count (L.plan P (arrange P hp hi) hx hk hu hv) (span u v) ≤
      5*(L.localScale P)^3 := by
  let n := L.localScale P
  have one : 1 ≤ n := by unfold n localScale;omega
  have count : P.products ≤ n := by unfold n localScale Bilinear.work;omega
  have x' : x ≤ n := by unfold n localScale size;omega
  have y' : y ≤ n := by unfold n localScale size;omega
  have e' : e ≤ n := by unfold n localScale size;omega
  have r' : r ≤ n := by unfold n localScale size;omega
  have span' : span u v ≤ n := by
    exact (Nat.findGreatest_le _).trans ((min_le_left ..).trans (by unfold n localScale size;omega))
  have cut : cutoff P.products I ≤ n :=
    (cutoff_le_iff hi).mpr (count.trans (Nat.le_mul_of_pos_right _ hi))
  have p := Nat.mul_le_mul count (Nat.mul_le_mul x' y')
  have q := Nat.mul_le_mul cut e'
  have z := Nat.mul_le_mul cut r'
  simp [Routes.count,plan,FiniteFormula.grid]
  change P.products*(x*y) + cutoff P.products I*e + cutoff P.products I*r + span u v + 1 ≤ 5*n^3
  nlinarith only [p,q,z,span',one_le_pow₀ (n:=3) one,
    Nat.le_self_pow (by decide : 3≠0) n,Nat.pow_le_pow_right one (by decide : 2 ≤ 3)]

theorem routing_bound : L.routing P hp hi hx hk hu hv ≤ 512000*(L.localScale P)^11 := by
  let F := L.plan P (arrange P hp hi) hx hk hu hv
  have h := (Routes.visits_bound F (span_spec hu hv).1).trans
    (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (L.table_size P hp hi hx hk hu hv) 3))
  exact (Nat.mul_le_mul_left (128*L.localScale P*L.localScale P) h).trans (le_of_eq (by ring))

end Frame
end ThinMatmul.WordRAM.Flat
