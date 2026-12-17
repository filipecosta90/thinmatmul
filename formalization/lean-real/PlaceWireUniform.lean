import PlaceWireCapacity

set_option autoImplicit false
set_option maxHeartbeats 1400000
set_option maxRecDepth 5300
namespace ThinMatmul.ChainRows.Prefix.HistoryCost.WireCost
open Cascade.Compile (Poly)
open ThinMatmul.ChainRows.Prefix.HistoryCost.Mask (inputWidth sliceFee)

def factors (n : ℕ) :=
  orderPrice n + proposalPrice n + clockFee (inputWidth n (n^6)) (n^6) (n^100)

theorem factors_poly : Poly factors := by
  have c := Poly.constant
  have e : Poly Population.ell := by
    refine ⟨1,fun n => ?_⟩
    rw [pow_one,Population.ell]; have := Nat.log2_le_self (n-1);omega
  have n := Poly.linear.power 6
  have s := Poly.linear.power 100
  have g := (c 40).mul e
  have h : Poly (fun i => inputWidth i (i^6)) := (g.mul n).add g
  have a := (h.add (c 1)).add (c 1)
  have w := (((a.mul s).add ((c 2).mul s)).add ((c 2).mul h)).add (c 16)
  have sl : Poly (fun i => sliceFee (inputWidth i (i^6)) (i^100)) :=
    ((((((c 6).mul s).add (c 2)).mul ((((c 2).mul s).add (c 1)).power 2)).add
      ((s.mul (w.power 3)).add (c 1))).add (c 12)).add (w.power 3)
  have links := (((s.add s).add (c 8)).power 2)
  have clock := (n.mul (sl.add links)).add (c 1)
  have rad := ((n.mul sl).add (c 1)).add ((c 24).mul (((n.add h).add (c 12)).power 3))
  have order : Poly orderPrice :=
    (rad.add rad).add ((c 64).mul (((Poly.linear.add h).add (c 12)).power 3))
  exact (order.add proposal_poly).add clock

def ceiling (W M : ℕ) :=
  let axes := 4+W^100*(M+expandMax W)
  let dial := M + (4+W^6*expandMax W) + (3*axes+2*expandMax W) + expandMax W
  let H := W^100+W^6
  let out := dial + expandMax W + 32*H*W*(2*H+1)^2 +
    64*(W+W+W+W+10)^3 + 4*W^6+4+M
  out + M + (axes+8*(W+1)) + (axes+8*(W+1)) + 32*(W+W+W+W+8)^2

theorem to_ceiling {n W M : ℕ} (hn : n ≤ W) (h : factors n ≤ M) :
    formPrice n W ≤ ceiling W M := by
  unfold factors at h
  have a : orderPrice n ≤ M := (Nat.le_add_right ..).trans ((Nat.le_add_right ..).trans h)
  have b : proposalPrice n ≤ M := (Nat.le_add_left ..).trans ((Nat.le_add_right ..).trans h)
  have c := (Nat.le_add_left _ (orderPrice n + proposalPrice n)).trans h
  simp only [formPrice,outerPrice,wheelPrice,wireRowsPrice,axesPrice,ceiling]
  gcongr

theorem ceiling_poly {w p : ℕ → ℕ} (x : Poly w) (m : Poly p) :
    Poly (fun i => ceiling (w i) (p i)) := by
  have c := Poly.constant
  have y := x.add (c 1)
  have z : Poly (fun i => expandMax (w i)) :=
    (((c 32).mul y).mul y).mul (((x.add x).add (c 8)).power 2)
  have a := (c 4).add ((x.power 100).mul (m.add z))
  have d := ((m.add ((c 4).add ((x.power 6).mul z))).add
    (((c 3).mul a).add ((c 2).mul z))).add z
  have ht := (x.power 100).add (x.power 6)
  have ar := (((c 32).mul ht).mul x).mul ((((c 2).mul ht).add (c 1)).power 2)
  have e := ((x.add x).add x).add x
  have out := (((((d.add z).add ar).add ((c 64).mul ((e.add (c 10)).power 3))).add
    ((c 4).mul (x.power 6))).add (c 4)).add m
  have q := a.add ((c 8).mul y)
  exact (((out.add m).add q).add q).add ((c 32).mul ((e.add (c 8)).power 2))

end ThinMatmul.ChainRows.Prefix.HistoryCost.WireCost
