import ThinMatmul.WindowCharge
import ThinMatmul.WindowScanRead

/-!
# Total size of the short lists in reader blocks

Pay the ceiling in each block from that block's own window charge.
Taking the nth power first avoids a second round of ceilings when the
individual expansions are multiplied.
-/
namespace ThinMatmul.WindowPath
open ScanCost Population BlockVariance WideList
variable {n φ q t d cost : Nat}

def limit (n t d cost : Nat) :=
  2^t * (n^213)^(t + cutoff (6*t*(2*d)*cost) n)

theorem exponent (p : Parameters n φ q t d) (hc : 0 < cost) :
    (t + cutoff (6*t*(2*d)*cost) n)*n ≤ 28*q*cost := by
  obtain ⟨hn,ht,_⟩ := p.positive
  obtain ⟨_,_,_,top,tn,_⟩ := p.shapes
  have low := Nat.le_trans p.large p.many
  have tq : t ≤ q := by have := Nat.mul_le_mul_left t p.pos; omega
  have td : d*t ≤ 2*q := by omega
  have h := Nat.mul_le_mul_right cost td
  have le := Nat.le_mul_of_pos_right q hc
  have e := ceil_upper (p := 6*t*(2*d)*cost) hn
  rw [show 6*t*(2*d)*cost = 12*(d*t*cost) by grind] at e ⊢
  rw [Nat.add_mul,Nat.mul_assoc 28]
  rw [Nat.mul_assoc 2] at h
  omega

theorem power (p : Parameters n φ q t d) (hc : 0 < cost) :
    (limit n t d cost)^n ≤ 2^(5992*q*(cost*ell n)) := by
  let a := t + cutoff (6*t*(2*d)*cost) n
  have le : t ≤ a*ell n :=
    Nat.le_trans (Nat.le_add_right t _) (Nat.le_mul_of_pos_right _ (ell_pos _))
  have base : n^213 ≤ 2^(ell n * 213) := by
    rw [Nat.pow_mul]
    exact Nat.pow_le_pow_left (ell_lower n) _
  have block : limit n t d cost ≤ 2^(214*(a*ell n)) := by
    apply Nat.le_trans (Nat.mul_le_mul (Nat.pow_le_pow_right (by decide) le)
      (Nat.pow_le_pow_left base a))
    rw [← Nat.pow_mul,← Nat.pow_add]
    exact Nat.le_of_eq (congrArg (fun b => 2^b) (by grind))
  apply Nat.le_trans (Nat.pow_le_pow_left block n)
  rw [← Nat.pow_mul]
  apply Nat.pow_le_pow_right (by decide)
  have step := Nat.mul_le_mul_left 214 (Nat.mul_le_mul_right (ell n) (exponent p hc))
  change 214*(a*n*ell n) ≤ _ at step
  rw [show 214*(a*ell n)*n = 214*(a*n*ell n) by ac_rfl]
  exact Nat.le_trans step (Nat.le_of_eq (by grind))

theorem weighted (p : Parameters n φ q t d) (cs : List Nat) (pos : ∀ c ∈ cs, 0 < c) :
    (cs.map (limit n t d)).prod ^ n ≤ 2^(5992*q*(cs.sum*ell n)) := by
  induction cs with
  | nil => simp
  | cons c cs ih =>
    rw [List.map_cons,List.prod_cons,Nat.mul_pow,List.sum_cons,
      Nat.add_mul,Nat.mul_add,Nat.pow_add]
    exact Nat.mul_le_mul (power p (pos c List.mem_cons_self))
      (ih fun i hi => pos i (List.mem_cons_of_mem _ hi))

theorem total (hn : 513 ≤ n) :
    (costs (ell n) (allCounts n)).sum * ell n ≤ 528*n := by
  have h := combined (C := 0) (I := Nat) hn (by decide : 0 < 1)
    [] (by simp) (by simp)
  exact Nat.le_trans (Nat.mul_le_mul_right _ (Nat.le_add_right _ _))
    (by simpa only [Nat.mul_zero,Nat.add_zero] using h)

theorem bound_counts (hn : 513 ≤ n) (p : Parameters n φ q t d) (cs : List Nat)
    (blocks : cs.length ≤ (allCounts n).length) (wins : cs.sum ≤ (allCounts n).sum) :
    ((costs (ell n) cs).map (limit n t d)).prod ≤ 2^(3163776*q) := by
  have sub : (costs (ell n) cs).sum ≤ (costs (ell n) (allCounts n)).sum := by
    rw [costs_sum,costs_sum]
    exact Nat.add_le_add (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ blocks))
      (Nat.mul_le_mul_left _ wins)
  have room := Nat.le_trans (Nat.mul_le_mul_right (ell n) sub) (total hn)
  apply (Nat.pow_le_pow_iff_left (by omega : n ≠ 0)).mp
  rw [← Nat.pow_mul]
  apply Nat.le_trans (weighted p _ ?_)
  · apply Nat.pow_le_pow_right (by decide)
    apply Nat.le_trans (Nat.mul_le_mul_left (5992*q) room)
    exact Nat.le_of_eq (by grind)
  · intro c hc
    obtain ⟨r,_,rfl⟩ := List.mem_map.mp hc
    have := ell_pos n
    omega

theorem product_bound (hn : 513 ≤ n) (p : Parameters n φ q t d) :
    ((costs (ell n) (allCounts n)).map (limit n t d)).prod ≤ 2^(3163776*q) :=
  bound_counts hn p _ (Nat.le_refl _) (Nat.le_refl _)

end ThinMatmul.WindowPath

namespace ThinMatmul.ReaderPolicy.DyadicBlock.Budget
open Lean.Grind Std Layer BlockVariance
universe u v
variable {K : Type u} [CommRing K] {N d b k : Nat}
    {A : Type v} [Field A] [LE A] [DecidableLE A] [LT A] [LawfulOrderLT A]
    [IsLinearOrder A] [OrderedRing A] (w : Budget K N d b k)

theorem base_bound {j : Nat} (hn : 2 ≤ N) (hj : j ≤ N^14) :
    2*(j*(N^5*N^192))+1 ≤ N^213 := by
  rw [← Nat.pow_add N 5 192]
  have le := Nat.mul_le_mul_right (N^5*N^192) hj
  rw [← Nat.pow_add,← Nat.pow_add] at le
  have top : 4*N^(14+(5+192)) ≤ N^213 := by
    rw [show 213 = 2+(14+(5+192)) by decide,Nat.pow_add N 2]
    exact Nat.mul_le_mul_right _ (Nat.pow_le_pow_left hn 2)
  have : 0 < N^(14+(5+192)) := Nat.pow_pos (by omega)
  omega

theorem single_paths (bias : Bias A) (h : Nat) (hd : d ≤ N^5) (hk : k ≤ N) (t : Nat)
    (z : w.Address h t) :
    (w.paths bias h t z).length ≤ WindowPath.limit N t d (2*k+16*(parts k w.bands).length) :=
  Nat.le_trans (w.term_bound bias h t z)
    (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (base_bound w.hn (w.prefix_depth hd hk)) _))

end ThinMatmul.ReaderPolicy.DyadicBlock.Budget

namespace ThinMatmul.WindowPath
open Lean.Grind Std Layer BlockVariance Population ReaderPolicy.DyadicBlock
universe u v r
variable {K : Type u} [CommRing K] {n φ q t d b : Nat}
    {A : Type v} [Field A] [LE A] [DecidableLE A] [LT A] [LawfulOrderLT A]
    [IsLinearOrder A] [OrderedRing A] {I : Type r}

/-- Each index can carry its own layout, policy and output address.
The counts need not be in schedule order. -/
theorem actual_product (hn : 513 ≤ n) (p : WideList.Parameters n φ q t d)
    (ix : List I) (w : I → Budget K n d b (ell n)) (bias : I → Bias A) (h : I → Nat)
    (z : ∀ i, (w i).Address (h i) t)
    (blocks : ix.length ≤ (allCounts n).length)
    (wins : (ix.map (fun i => (w i).cuts.count)).sum ≤ (allCounts n).sum) :
    (ix.map fun i => ((w i).paths (bias i) (h i) t (z i)).length).prod ≤ 2^(3163776*q) := by
  have hk : ell n ≤ n := by have := ell_small (n := n) (by omega); omega
  refine Nat.le_trans ?_ (bound_counts hn p _ (by rw [List.length_map]; exact blocks) wins)
  clear wins blocks
  induction ix with
  | nil => exact Nat.le_refl _
  | cons i ix ih =>
    simp only [List.map_cons,List.prod_cons,costs] at ih ⊢
    exact Nat.mul_le_mul ((w i).single_paths (bias i) (h i) p.shapes.2.1 hk t (z i)) ih

theorem dyadic_estimate (hn : 513 ≤ n) (p : WideList.Parameters n φ q t d)
    (ix : List I) (w : I → Budget K n d (Dyadic.level n) (ell n)) (size : I → Nat)
    (order : (ix.map (fun i => (w i).bands)).Perm
      (List.replicate 3 (splitBlocks n (Dyadic.level n) (sigma n) (ell n))).flatten)
    (localBound : ∀ i, d ≤ n^5 → ell n ≤ n → size i ≤
      limit n t d (2*ell n+16*(parts (ell n) (w i).bands).length)) :
    (ix.map size).prod ≤ 2^(3163776*q) := by
  have counts : (ix.map (fun i => (w i).cuts.count)).Perm (allCounts n) := by
    have hc := order.map fun bands => (parts (ell n) bands).length
    rw [List.map_map,List.map_flatten,List.map_replicate] at hc
    exact hc
  have same (a b : List Nat) (e : a.Perm b) : a.sum = b.sum := by
    induction e with
    | nil => rfl
    | cons _ _ ih => rw [List.sum_cons,List.sum_cons,ih]
    | swap => simp only [List.sum_cons]; omega
    | trans _ _ hi hj => exact hi.trans hj
  have hk : ell n ≤ n := by have := ell_small (n := n) (by omega); omega
  refine Nat.le_trans ?_ (bound_counts hn p _ (Nat.le_of_eq counts.length_eq)
    (Nat.le_of_eq (same _ _ counts)))
  clear counts order
  induction ix with
  | nil => exact Nat.le_refl _
  | cons i ix ih =>
    simp only [List.map_cons,List.prod_cons,costs] at ih ⊢
    exact Nat.mul_le_mul (localBound i p.shapes.2.1 hk) ih

/-- The three passes through the actual dyadic partition. A different
traversal order in each pass is harmless. -/
theorem dyadic_product (hn : 513 ≤ n) (p : WideList.Parameters n φ q t d)
    (ix : List I) (w : I → Budget K n d (Dyadic.level n) (ell n)) (bias : I → Bias A)
    (h : I → Nat) (z : ∀ i, (w i).Address (h i) t)
    (order : (ix.map (fun i => (w i).bands)).Perm
      (List.replicate 3 (splitBlocks n (Dyadic.level n) (sigma n) (ell n))).flatten) :
    (ix.map fun i => ((w i).paths (bias i) (h i) t (z i)).length).prod ≤ 2^(3163776*q) := by
  exact dyadic_estimate hn p ix w _ order fun i hd hk =>
    (w i).single_paths (bias i) (h i) hd hk t (z i)

end ThinMatmul.WindowPath
