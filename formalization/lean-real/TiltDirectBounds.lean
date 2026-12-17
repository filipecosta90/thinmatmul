import TiltDirectTraversal

/-! Source-side generation from integer vectors. The range sum belongs
only to the upper bound. Each execution factors its own actual modulus. -/
set_option autoImplicit false
set_option maxHeartbeats 1400000
set_option maxRecDepth 6300
set_option exponentiation.threshold 4096

namespace ThinMatmul.BudgetTransfer.Flat
open IntegralAlgebra IntegralPlain ShortListScale SmoothOrders
open Cascade.Compile (Poly sum_bounded)
variable {I x y k m n q t d C M u v D N L : ℕ} {ρ : ℝ}

def basisLimit (N : ℕ) := ((List.range (N^3000+1)).map Digits.setupPrice).sum

theorem basisLimit_poly : Poly basisLimit := by
  obtain ⟨b,hb⟩ := Digits.setup_poly
  let z := Poly.linear.power 3000
  obtain ⟨k,hk⟩ := (z.add (Poly.constant 1)).mul ((z.add (Poly.constant 2)).power b)
  refine ⟨k,fun N => le_trans ?_ (hk N)⟩
  unfold basisLimit
  have less (m : ℕ) (hm : m ∈ List.range (N^3000+1)) :
      Digits.setupPrice m ≤ (N^3000+2)^b :=
    (hb m).trans (Nat.pow_le_pow_left (Nat.add_le_add_right
      (Nat.le_of_lt_succ (List.mem_range.mp hm)) 2) b)
  simpa only [List.length_range] using sum_bounded _ _ less

def extraCap (C D N : ℕ) :=
  let P := directBase C D N
  Direct.cap (P^3) + 3*basisLimit N + (P+1)*Direct.Bundle.index (N^3000)

theorem extraCap_poly (C D : ℕ) : Poly (extraCap C D) := by
  let p := directBase_poly C D
  let c := Poly.constant
  have i : Poly (fun N => Direct.Bundle.index (N^3000)) :=
    (c 128).mul ((((Poly.linear.power 3000).add (c 2))).power 6)
  exact ((Direct.cap_poly (p.power 3)).add ((c 3).mul basisLimit_poly)).add
    ((p.add (c 1)).mul i)

theorem Data.extra_le (a : Data I x y k m)
    (hn : 513 ≤ n) (hm : M^2 ≤ n) (pos : 1 ≤ M)
    (p : WideList.Parameters n (Φ n) q t d) (s : Fits I x y k) (h : a.WideValid n d C M)
    (room : q ≤ u*v) (copies : 7 ≤ I) (fit : 2^(n*q) ≤ N) (hu : u ≤ N) (hv : v ≤ N)
    (sizes : I^t ≤ N^D ∧ x^t ≤ N^D ∧ y^t ≤ N^D)
    (loaded : Writing.Ready a (viewBase C D N)) (modulus : m ≤ dim n) :
    (a.vectors t u v).extra h.hm ≤ extraCap C D N := by
  obtain ⟨ready,small⟩ := a.direct_guard hn hm pos p s h room copies fit hu hv sizes loaded
  have size := (a.vectors_size hn hm pos p s h room).trans small
  have positive := ((phi_bounds hn).1.trans_le p.many).trans_le room
  have inc : viewBase C D N ≤ directBase C D N := Nat.le_add_left ..
  have visits := a.traversal_le s h p.positive.2.1 positive ready
    (loaded.X.trans inc) (loaded.Y.trans inc) (loaded.Z.trans inc) size
  have order : m ≤ N^3000 := by
    refine modulus.trans ((Aspect.Scale.room_cost hn p.many).2.2.1.trans ?_)
    rw [mul_comm,pow_mul]
    exact Nat.pow_le_pow_left (guarded_power p fit).1 _
  have setup : Digits.setupPrice m ≤ basisLimit N :=
    List.single_le_sum (fun _ _ => Nat.zero_le _) _
      (List.mem_map_of_mem (List.mem_range.mpr (Nat.lt_succ_of_le order)))
  have lookup : Direct.Bundle.index m ≤ Direct.Bundle.index (N^3000) := by
    unfold Direct.Bundle.index
    gcongr
  exact Nat.add_le_add (Nat.add_le_add visits (Nat.mul_le_mul_left _
    ((Digits.setup m h.hm).paid.trans setup))) (Nat.mul_le_mul (Nat.succ_le_succ size) lookup)

def directExtraLimit (C D N : ℕ) := N^3000 * extraCap C D N

theorem directExtraLimit_poly (C D : ℕ) : Poly (directExtraLimit C D) :=
  (Poly.linear.power 3000).mul (extraCap_poly C D)

theorem directExtraLimit_eight (C D : ℕ) : Poly (fun N => directExtraLimit C D (8*N)) := by
  obtain ⟨p,h⟩ := directExtraLimit_poly C D
  obtain ⟨r,g⟩ := ((((Poly.constant 8).mul Poly.linear).add (Poly.constant 2)).power p)
  exact ⟨r,fun N => (h (8*N)).trans (g N)⟩

end ThinMatmul.BudgetTransfer.Flat
