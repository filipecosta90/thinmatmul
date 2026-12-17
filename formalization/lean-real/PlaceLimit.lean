import PlaceActual

/-! The actual rank-mask arithmetic has a uniform polynomial bound. -/
set_option autoImplicit false
set_option maxHeartbeats 1500000
namespace ThinMatmul.ChainRows.Prefix.HistoryCost.Mask
open Cascade.Compile (Poly)
open Population (ell)

theorem field_poly {H N S : ℕ → ℕ} (h : Poly H) (n : Poly N) (s : Poly S) :
    Poly (fun i => coordSize (H i) (N i)) ∧
    Poly (fun i => coordFee (H i) (N i) (S i)) ∧
    Poly (fun i => fetchFee (N i) (H i) (S i) (coordFee (H i) (N i) (S i))) := by
  have c := Poly.constant
  have a := (h.add (c 1)).add (c 1)
  have w : Poly (fun i => fieldSize (H i) (S i)) :=
    (((a.mul s).add ((c 2).mul s)).add ((c 2).mul h)).add (c 16)
  have sl : Poly (fun i => sliceFee (H i) (S i)) :=
    ((((((c 6).mul s).add (c 2)).mul ((((c 2).mul s).add (c 1)).power 2)).add
      ((s.mul (w.power 3)).add (c 1))).add (c 12)).add (w.power 3)
  have p : Poly (fun i => packSize (H i) (N i)) :=
    (n.mul (((a.mul n).add h).add (c 4))).add (c 1)
  have t := ((n.mul sl).add (c 1)).add (p.power 3)
  have z : Poly (fun i => coordSize (H i) (N i)) := (p.add (h.add (c 1))).add (c 1)
  have cost : Poly (fun i => coordFee (H i) (N i) (S i)) :=
    ((t.add t).add (h.add (c 1))).add (z.power 3)
  have pre := (c 1).add (n.mul ((sl.add n).add (c 4)))
  have f := (((n.mul sl).add (c 1)).add (((a.mul n).add (c 1)).power 3)).add cost
  exact ⟨z,cost,sl.add (s.mul ((((f.add pre).add (p.power 3)).add (w.power 3)).add (c 12)))⟩

theorem price_poly : Poly (fun n => price n (n^6) (n^100)) := by
  have c := Poly.constant
  have e : Poly ell := by
    refine ⟨1,fun n => ?_⟩
    rw [pow_one,ell]
    have := Nat.log2_le_self (n-1)
    omega
  have n := Poly.linear.power 6
  have s := Poly.linear.power 100
  have a := (c 40).mul e
  have h : Poly (fun i => inputWidth i (i^6)) := (a.mul n).add a
  obtain ⟨z,_,w⟩ := field_poly h n s
  have m := ((z.mul (n.add (c 1))).add (c 1)).add (c 1)
  have f := ((c 20).mul (((c 64).mul m).add (c 1))).mul ((s.add (c 1)).power 2)
  have q := ((c 3).add (z.mul (c 4))).add (c 1)
  exact (c 2).add (n.mul (w.add (((f.add q).add (c 8)).power 3)))

end ThinMatmul.ChainRows.Prefix.HistoryCost.Mask
