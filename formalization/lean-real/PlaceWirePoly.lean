import PlaceWireQuery

/-! Uniformity in the lengths of the expanded schedules. No entry
cost assumes an oracle for equality on the remaining coordinates. -/
set_option autoImplicit false
set_option maxHeartbeats 1200000
set_option maxRecDepth 5800
namespace ThinMatmul.ChainRows.Prefix.HistoryCost.WireCost
open Cascade.Compile (Poly)
open ThinMatmul.ChainRows.Prefix.HistoryCost.Mask (inputWidth fieldSize sliceFee)

theorem readFee_poly {X : ℕ → ℕ} (x : Poly X) :
    Poly (fun i => readFee i (X i)) := by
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
  have step := ((c 2).mul ((((c 6).mul s).add (c 2)).mul (((s.add s).add (c 1)).power 2))).add
    ((c 12).mul (((x.add s).add (c 8)).power 2))
  have rad := ((n.mul sl).add (c 1)).add ((c 24).mul (((n.add h).add (c 12)).power 3))
  have dot := (x.add (c 4)).add (s.mul (rad.add ((c 12).mul (((x.add h).add (c 8)).power 2))))
  have lookup : Poly (fun i => lookupFee i (i^6) (i^100) (X i)) :=
    (((((x.add (c 4)).add (n.mul step)).add dot).add dot).add clock).add (c 24)
  have rpt := (s.add ((c 3).mul s)).mul ((c 2).mul ((c 2).add (s.mul links)))
  exact (((lookup.add clock).add cost_poly).add rpt).add (c 16)

theorem log_poly {x : ℕ → ℕ} (p : Poly x) : Poly (fun i => (x i).log2) := by
  obtain ⟨k,h⟩ := p
  exact ⟨k,fun i => (Nat.log2_le_self _).trans (h i)⟩

variable {len top s rows ys xs copies : ℕ → ℕ}

theorem rankFee_poly (l : Poly len) (r : Poly rows) :
    Poly (fun i => rankFee (len i) (rows i) (readFee i (rows i).log2)) := by
  have c := Poly.constant
  exact (r.mul ((readFee_poly (log_poly r)).add (c 8))).add (((c 4).mul l).add (c 4))

theorem findFee_poly (l : Poly len) (t : Poly top) (a : Poly s) (y : Poly ys) (r : Poly rows) :
    Poly (fun i => findFee (len i) (top i) (s i) (ys i).log2
      (readFee i (rows i).log2) (rows i)) := by
  have c := Poly.constant
  have h := (((c 8).mul l).add (c 2)).mul ((((c 2).mul t).add (c 1)).power 2)
  have p := ((((readFee_poly (log_poly r)).add h).add (equal_poly a (log_poly y))).add
    (c 12)).add (c 8)
  exact (((r.mul p).add (c 2)).add ((c 4).mul r)).add (c 2)

theorem roomPrice_poly (t : Poly top) (d : Poly copies) (x : Poly xs) (y : Poly ys) (a : Poly s) :
    Poly (fun i => rowPrice (top i) (copies i) (xs i) (ys i) (equalFee (s i) (ys i).log2)) :=
  rowPrice_poly t d x y (equal_poly a (log_poly y))

end ThinMatmul.ChainRows.Prefix.HistoryCost.WireCost
