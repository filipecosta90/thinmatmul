import PlaceWirePrepare

/-! One uniform arithmetic budget for an active group. We charge
the complete root-tuple, carried and terminal enumerations, the
history table and a fresh source selection for every outer X cell. -/
set_option autoImplicit false
set_option maxHeartbeats 1450000
set_option maxRecDepth 6500
namespace ThinMatmul.ChainRows.Prefix.HistoryCost.WireCost
open Cascade.Compile (Poly)
open PackedHistory (Batch)
open SingleRun (ranks)
open MultiState (schedule)
variable {n W X Y Z s : ℕ} {l : List Batch}

private theorem linear_cost (X : ℕ) : X+4 ≤ (0+4)*(X+1)^2 := by
  nlinarith

private theorem quadratic_cost (X T : ℕ) :
    12*(X+T+8)^2 ≤ 12*(0+T+8)^2*(X+1)^2 := by
  rw [Nat.mul_assoc,← Nat.mul_pow]
  gcongr
  nlinarith

private theorem constant_cost (k X : ℕ) : k ≤ k * (X+1)^2 :=
  Nat.le_mul_of_pos_right _ (by positivity)

private theorem scale_add {x y a b k : ℕ} (h : x ≤ a*k) (g : y ≤ b*k) :
    x+y ≤ (a+b)*k := (Nat.add_le_add h g).trans_eq (Nat.add_mul _ _ _).symm

private theorem scale_mul (m : ℕ) {x a k : ℕ} (h : x ≤ a*k) :
    m*x ≤ m*a*k := (Nat.mul_le_mul_left _ h).trans_eq (Nat.mul_assoc _ _ _).symm

theorem read_scale (n X : ℕ) : readFee n X ≤ readFee n 0 * (X+1)^2 := by
  have a (S : ℕ) : nextFee S X ≤ nextFee S 0 * (X+1)^2 :=
    scale_add (constant_cost _ X) (quadratic_cost X S)
  have b (H N S : ℕ) : dotFee H N S X ≤ dotFee H N S 0 * (X+1)^2 :=
    scale_add (linear_cost X) (scale_mul S (scale_add (constant_cost (radixFee H N S) X)
      (quadratic_cost X H)))
  have e (N S : ℕ) : lookupFee n N S X ≤ lookupFee n N S 0 * (X+1)^2 :=
    scale_add (scale_add (scale_add (scale_add
      (scale_add (linear_cost X) (scale_mul N (a S))) (b (HistoryCost.Mask.inputWidth n N) N S))
      (b (HistoryCost.Mask.inputWidth n N) N S)) (constant_cost _ X)) (constant_cost 24 X)
  exact scale_add (scale_add (scale_add (scale_add (e (n^6) (n^100))
    (constant_cost _ X)) (constant_cost _ X)) (constant_cost _ X)) (constant_cost 16 X)

def single (n I u s X Y Z : ℕ) (l : List Batch) :=
  3*prepareFee s (X+Y+Z) + totalFee n I u Z +
    (u*I*I*Y) * findFee l.length (height l) s Y.log2 (readFee n Z.log2) Z

def groupMax (W m : ℕ) :=
  let k := m*(W+1)^2
  let a := 2*W^5
  3*prepareFee a (W+W+W) + limit W W W W (k+2) 0 +
    (W*W*W*W)*findFee (W^6) (W^100+W^6) a W k W

theorem single_le {I u : ℕ} (hn : n ≤ W) (hi : I ≤ W) (hu : u ≤ W)
    (hs : s ≤ 2*W^5) (hx : X ≤ W) (hy : Y ≤ W) (hz : Z ≤ W)
    (hl : l.length ≤ n^6) (hm : 1 + mass l ≤ n^100) {m : ℕ} (hp : readFee n 0 ≤ m) :
    single n I u s X Y Z l ≤ groupMax W m := by
  have lW : l.length ≤ W^6 := hl.trans (Nat.pow_le_pow_left hn _)
  have y := (Nat.log2_le_self _).trans hy
  have z := (Nat.log2_le_self _).trans hz
  have ht : height l ≤ W^100 + W^6 := by
    have := Nat.pow_le_pow_left hn 100
    unfold height;omega
  have h : readFee n Z.log2 ≤ m*(W+1)^2 :=
    (read_scale _ _).trans (Nat.mul_le_mul hp (by gcongr))
  simp only [single,groupMax,prepareFee,expandMax,totalFee,limit,readPrice,rate,
    findFee,equalFee,sameFee]
  gcongr

theorem groupMax_poly {W m : ℕ → ℕ} (w : Poly W) (p : Poly m) :
    Poly (fun i => groupMax (W i) (m i)) := by
  have c := Poly.constant
  have k := p.mul ((w.add (c 1)).power 2)
  have a := (c 2).mul (w.power 5)
  have pre := (c 3).mul (prepare_poly a ((w.add w).add w))
  have t := limit_poly w w w w (k.add (c 2)) (c 0)
  have l := w.power 6
  have top := (w.power 100).add l
  have h := (((c 8).mul l).add (c 2)).mul ((((c 2).mul top).add (c 1)).power 2)
  have b := (((k.add h).add (equal_poly a w)).add (c 12)).add (c 8)
  have f := (((w.mul b).add (c 2)).add ((c 4).mul w)).add (c 2)
  exact (pre.add t).add ((((w.mul w).mul w).mul w).mul f)

end ThinMatmul.ChainRows.Prefix.HistoryCost.WireCost
