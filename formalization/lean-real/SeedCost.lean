import SeedInstall

/-! The order-search charge of an individual page is subpolynomial
when the scale grows. For fixed minimum scale it is polynomial with
a degree independent of the actual scale or aspect ratio. -/
set_option autoImplicit false
set_option maxHeartbeats 450000
set_option exponentiation.threshold 3000
namespace ThinMatmul.BudgetTransfer.Flat.Sweep
open ShortListScale SmoothOrders SingleRun Population Cascade.Compile
variable {n d M N t L : ℕ}

theorem depth_orders (a : Three n d M) (hn : 513 ≤ n) (hm : M^2 ≤ n)
    (hd : Φ n ≤ d) (hu : d ≤ n^5) :
    cost a ≤ ceiling (2^d) := by
  let N := 2^d
  have small : n ≤ N := ((parameters hn hd).large.trans hd).trans Nat.lt_two_pow_self.le
  have top : 2^commonBits n ≤ N^2456 := by
    dsimp only [N]
    rw [← pow_mul,mul_comm d]
    have le : n*ell n^2 ≤ d := (Nat.mul_le_mul_left n (BlockVariance.parameters hn).2.1).trans hd
    rw [commonBits,mul_assoc]
    exact Nat.pow_le_pow_right (by decide) (Nat.mul_le_mul_left 2456 le)
  have lo : n*r n*ell n ≤ d := by rw [Nat.mul_assoc]; exact hd
  have count := distinct_lengths (gs:=a.lists) hn (convolution n) fun _ hs =>
    (transform_cap a hn hm lo hu hs).2
  have bits := (common_bound count).trans top
  have ell_le : ell n ≤ n := by have := ell_small (show 257 ≤ n by omega); omega
  have le : (needed n a.lists).card ≤ 52*N*N := by
    exact count.trans (Nat.mul_le_mul (Nat.mul_le_mul_left 52 small) (ell_le.trans small))
  have num : (primes n).entries.length ≤ N^26+3 := by
    simp only [primes,IntegralPlain.indices,Finset.length_sort,Finset.card_univ,Fintype.card_coe]
    rw [SmoothOrders.choices,Nat.primesLE_eq_filter_range]
    refine (Finset.card_filter_le _ _).trans ?_
    rw [Finset.card_range]
    exact Nat.add_le_add_right (Nat.pow_le_pow_left small 26) 3
  unfold cost
  refine (sum_bounded (primes n).entries _ (fun p _ =>
    issue_cost (lengthAt n a.lists) n (2^maxBits n) p.val)).trans ?_
  rw [Fintype.card_coe]
  have prod := Nat.mul_le_mul le bits
  exact Nat.mul_le_mul num (Nat.add_le_add
    (Nat.mul_le_mul bits (Nat.add_le_add_left prod 1)) prod)


theorem vanishing :
    ∀ p : ℕ, ∃ B : ℕ, ∀ {n N : ℕ} (hn : 513 ≤ n), B ≤ n →
      ∀ (i : PageIndex n N) (j : Fin (n+1)),
        cost (script hn (depth i) j)^p ≤ 8*N := by
  obtain ⟨k,price⟩ := polynomial
  intro p
  refine ⟨2*k*p,?_⟩
  intro n N hn big i j
  have hd : Φ n ≤ depth i := (depthIndex i).property
  have pos : 0 < depth i := by have := (parameters hn hd).large.trans hd;omega
  have low : 2 ≤ 2^depth i := by
    simpa using Nat.pow_le_pow_right (show 0<2 by decide) pos
  have extra : 2^depth i + 2 ≤ 2^(2*depth i) := by
    rw [two_mul,pow_add]
    exact (Nat.add_le_add_left low _).trans (by rw [← mul_two];exact Nat.mul_le_mul_left _ low)
  have initial := (depth_orders (script hn (depth i) j) hn (by simp) hd
    (Nat.le_of_lt_succ (depthIndex i).val.isLt)).trans (price _)
  refine (Nat.pow_le_pow_left (initial.trans (Nat.pow_le_pow_left extra _)) p).trans ?_
  rw [← pow_mul,← pow_mul]
  apply le_trans _ (page_budget hn i)
  exact Nat.pow_le_pow_right (by decide) ((show 2*depth i*(k*p) = 2*k*p*depth i by ring).le.trans
    (Nat.mul_le_mul_right _ big))

theorem station_cost (g : Input n t L N) : (station g).2 ≤ 2*(8*N).log2 * ceiling (8*N) := by
  have hn := g.ready.large
  have fee (j : Aspect n t) : (block g j).2 ≤ pageCount n N * ceiling (8*N) := by
    simp only [block,pages_eq]
    have h (i : PageIndex n N) := orders (script hn (depth i) j.val) hn (by simp)
      (depthIndex i).property (Nat.le_of_lt_succ (depthIndex i).val.isLt) (page_budget hn i)
    exact (sum_bounded _ _ (fun i _ => h i)).trans (by rw [List.length_finRange])
  simp only [station,List.map_map,Function.comp_def]
  refine (sum_bounded _ _ (fun j _ => fee j)).trans ?_
  rw [← Nat.mul_assoc]
  exact Nat.mul_le_mul_right _ ((Nat.mul_le_mul_right _ (aspect_num n t)).trans
    (scale_rows (by omega) N))

end ThinMatmul.BudgetTransfer.Flat.Sweep
