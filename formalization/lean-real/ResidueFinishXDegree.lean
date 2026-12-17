import ResidueFinishXReplay

/-! A single degree works for all input orders, prime powers, heights,
numbers of axes and slot counts. -/
set_option autoImplicit false
set_option maxHeartbeats 1500000
set_option maxRecDepth 7200
namespace ThinMatmul.IntegralAlgebra.Modular.Expr.Select.Numeric
open BudgetTransfer.Flat.Sweep.Trial Cascade.Compile
open SmoothOrders (needed lengthAt Reserved)
open Initial (roots radius pos_order fit_order size_roots countSlots)
variable {M w h t d N P U : ℕ}

theorem parts_poly : Poly (fun U => partsPrice U U) := by
  have c := Poly.constant
  have u := Poly.linear
  have a := u.add (c 1)
  have b := u.add (c 2)
  have q := (c 32).mul (((b.mul b).add u).add (c 2))
  have dv := (a.mul (q.add (c 2))).add (c 1)
  have p := (u.mul ((dv.add q).add (c 2))).add q
  have l := a.mul ((((p.add dv).add (c 1)).add q).add (c 4))
  have pow := (u.mul q).add (c 1)
  have ord := (u.mul (((pow.add dv).add (c 2)).add (c 4))).add (c 4)
  exact (l.add ((c 2).mul a)).add (a.mul ((ord.add ord).add (c 3)))

theorem unit_poly : Poly (fun U => unit U U U U U U) := by
  have c := Poly.constant
  have u := Poly.linear
  have z := (((((u.add u).add u).add u).add u).add u).add (c 4)
  have b := z.add (c 2)
  have q := (c 32).mul (((b.mul b).add z).add (c 2))
  have dv := ((z.add (c 1)).mul (q.add (c 2))).add (c 1)
  exact ((((z.mul q).add (c 1)).add dv).add q).add (c 1)

def ceiling (i j U : ℕ) :=
  let edges := (3+6*U)*(U*(U+1))
  partsPrice U U +
    ((headers U U U + edges*each U (U+U) U U)*unit U U U U U U +
     ((U+2)^i + edges*(axisSize U (U+U)+1+2)^j))

theorem ceiling_poly (i j : ℕ) : Poly (ceiling i j) := by
  have c := Poly.constant
  have u := Poly.linear
  have a := u.add (c 1)
  have g := u.add u
  have b := (c 3).add ((c 6).mul u)
  have q := b.mul (u.mul a)
  have pair := ((u.mul u).add ((c 2).mul u)).add (c 12)
  have ax : Poly (fun U => axisSize U (U+U)) :=
    ((u.add (u.mul ((c 3).mul g))).add ((g.add (c 1)).mul pair)).add (g.mul (u.add (c 2)))
  have z := ax.add (c 1)
  have e : Poly (fun U => each U (U+U) U U) :=
    (((c 16).mul a).add ((c 12).mul z)).add
      ((c 1).add (u.mul ((c 4).add ((c 4).mul ((c 2).mul u)))))
  have hd : Poly (fun U => headers U U U) :=
    (((((c 32).mul a).mul a).add (((c 64).mul a).mul a)).add
      ((c 64).mul (a.power 2))).add ((((c 16).mul b).mul a).mul a)
  exact parts_poly.add (((hd.add (q.mul e)).mul unit_poly).add
    (((u.add (c 2)).power i).add (q.mul ((z.add (c 2)).power j))))

theorem budget_polynomial :
    ∃ k : ℕ, ∀ {M w h t d N P U : ℕ}, M ≤ U → w ≤ U → h ≤ U → t ≤ U →
      d ≤ U → N ≤ U → P ≤ U → budget M w h t d N P ≤ (U+2)^k := by
  obtain ⟨i,hi⟩ := Digits.setup_poly
  obtain ⟨j,hj⟩ := cap_poly
  obtain ⟨k,hk⟩ := ceiling_poly i j
  refine ⟨k,?_⟩
  intro M w h t d N P U a b c e f g r
  apply le_trans _ (hk U)
  have pa : partsPrice M w ≤ partsPrice U U := by
    unfold partsPrice onePrice listFee primeFee Digits.orderFee powFee divCost unitCost
    gcongr
  have hd : headers t d N ≤ headers U U U := by unfold headers;gcongr
  have un : unit M w h t d N ≤ unit U U U U U U := by
    dsimp only [unit,powFee,divCost,unitCost]
    gcongr
  have ax : axisSize M (h+t) ≤ axisSize U (U+U) := by unfold axisSize pairSize;gcongr
  have eachLe : each M (h+t) d N ≤ each U (U+U) U U := by unfold each;gcongr
  have ed : (3+6*d)*(N*(P+1)) ≤ (3+6*U)*(U*(U+1)) := by gcongr
  exact Nat.add_le_add pa (Nat.add_le_add
    (Nat.mul_le_mul (Nat.add_le_add hd (Nat.mul_le_mul ed eachLe)) un)
    (Nat.add_le_add ((hi M).trans (Nat.pow_le_pow_left (Nat.add_le_add_right a _) _))
      (Nat.mul_le_mul ed ((hj _).trans (Nat.pow_le_pow_left
        (Nat.add_le_add_right (Nat.add_le_add_right ax _) _) _)))))

end ThinMatmul.IntegralAlgebra.Modular.Expr.Select.Numeric
