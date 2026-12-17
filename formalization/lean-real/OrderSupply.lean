import OrderCoeff
import OrderVolume
import ThinMatmul.SingleRunCap

/-! Simultaneous transform orders for a three-run trace.
The dimension bound depends on the number of distinct lengths.
The shear count charges their full multiplicities. -/
namespace ThinMatmul.SmoothOrders
open Population SingleRun Finset
variable {n d M : ℕ}

def maxBits (n : ℕ) := 1000*n*(ell n)^2
def commonBits (n : ℕ) := 2456*n*(ell n)^2

theorem room_for_orders (hn : 513 ≤ n) :
    22*ell n ≤ n ∧ (n^4+1)*n^4*2^maxBits n ≤ 2^(n^4) := by
  have h := BlockVariance.logarithm hn
  have lo := ell_lower n
  have k : 6 ≤ ell n := by
    by_contra! hl
    have := Nat.pow_le_pow_right (by decide : 0 < 2) hl.le
    omega
  have large : 22*ell n ≤ n := by nlinarith
  refine ⟨large,supply_bits lo (le_refl _) ?_⟩
  unfold maxBits
  have sq : 251 ≤ n^2 := by nlinarith
  nlinarith [Nat.mul_le_mul_left n h, Nat.mul_le_mul_right (n^2) sq]

theorem distinct_lengths {gs : Lists} (hn : 513 ≤ n) (f : ℕ → Bool → ℕ)
    (cover : ∀ s ∈ transforms n gs, s ≠ 1 → ∃ k ≤ 24*n*ell n, ∃ b, s = f k b) :
    (needed n gs).card ≤ 52*n*ell n := by
  let K := Finset.range (24*n*ell n+1)
  have sub : needed n gs ⊆ insert (2^n) (insert (2^(n+1)) (K.image (fun i => f i true) ∪
      K.image (fun i => f i false))) := by
    intro s hs
    simp only [needed,mem_insert,mem_erase,List.mem_toFinset] at hs
    rcases hs with e|e|⟨ne,h⟩
    · exact mem_insert.mpr (.inl e)
    · exact mem_insert.mpr (.inr (mem_insert.mpr (.inl e)))
    obtain ⟨i,hi,b,rfl⟩ := cover s h ne
    have hit : i ∈ K := mem_range.mpr (by omega)
    apply mem_insert_of_mem
    apply mem_insert_of_mem
    cases b
    · exact mem_union_right _ (mem_image_of_mem _ hit)
    · exact mem_union_left _ (mem_image_of_mem _ hit)
  have le := (card_le_card sub).trans (card_insert_le _ _)
  have pair := (card_union_le (K.image (fun i => f i true)) (K.image (fun i => f i false))).trans
    (Nat.add_le_add card_image_le card_image_le)
  have mid := card_insert_le (2^(n+1)) (K.image (fun i => f i true) ∪ K.image (fun i => f i false))
  have num : K.card = 24*n*ell n+1 := card_range _
  have pos := Nat.mul_pos (by omega : 0 < n) (ell_pos n)
  rw [Nat.mul_assoc 24] at num
  rw [Nat.mul_assoc 52]
  omega

theorem common_bound {gs : Lists} (count : (needed n gs).card ≤ 52*n*ell n) :
    bound (needed n gs) n (2^maxBits n) ≤ 2^commonBits n := by
  have lo := ell_pos n
  have bits : n^26+2 ≤ 2^(28*ell n) := by
    have top : n^26 ≤ 2^(ell n*26) := by
      rw [pow_mul]
      exact Nat.pow_le_pow_left (ell_lower n) _
    have high := Nat.pow_le_pow_right (by decide : 0 < 2)
      (show ell n*26+2 ≤ 28*ell n by omega)
    rw [pow_add] at high
    have : 0 < 2^(ell n*26) := by positivity
    omega
  rw [bound,Fintype.card_coe]
  refine (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left bits _)).trans ?_
  rw [← pow_mul,← pow_add]
  apply Nat.pow_le_pow_right (by decide)
  refine (Nat.add_le_add_left (Nat.mul_le_mul_left _ count) _).trans ?_
  unfold maxBits commonBits
  exact le_of_eq (by ring)


theorem trace_lengths (a : Three n d M) (hn : 513 ≤ n) (hm : M^2 ≤ n)
    (hd : n*r n*ell n ≤ d) (hu : d ≤ n^5) (i : needed n a.lists) :
    n^22 ≤ lengthAt n a.lists i ∧ lengthAt n a.lists i ≤ 2^maxBits n := by
  have large := (room_for_orders hn).1
  refine ⟨transform_lower (ell_lower _) large (needed_shape i.property),?_⟩
  have k := ell_pos n
  have high : n+1 ≤ maxBits n := by
    unfold maxBits
    have := Nat.le_mul_of_pos_right (1000*n) (show 0 < (ell n)^2 by positivity)
    omega
  obtain ⟨s,hs⟩ := i
  change s ≤ _
  simp only [needed,mem_insert,mem_erase,List.mem_toFinset] at hs
  rcases hs with rfl|rfl|⟨_,hit⟩
  · exact Nat.pow_le_pow_right (by decide) (by omega)
  · exact Nat.pow_le_pow_right (by decide) high
  · exact (transform_cap a hn hm hd hu hit).1

theorem order_code (a : Three n d M) (hn : 513 ≤ n) (hm : M^2 ≤ n)
    (hd : n*r n*ell n ≤ d) (hu : d ≤ n^5) :
    let m := Select.moduli (lengthAt n a.lists) n (2^maxBits n)
    let w := Select.padding (lengthAt n a.lists) n (2^maxBits n)
    (∀ p, Reserved n (2^maxBits n) (lengthAt n a.lists) p.val (m p) (w p)) ∧
    (∀ p, m p ≤ 2^commonBits n) ∧
    (∀ p, let f := charge (paddedAt (w p))
          ((transforms n a.lists).map f).sum + 2*d*(f (2^n)+f (2^(n+1))) ≤ 11620*(n*d)) ∧
    ∀ (e : choices n → ℕ) (E : ℕ), (∀ j, e j ≤ E) →
      let c := Select.coefficients m e
      (∑ j, ((m j ^ e j : ℕ):ℤ)*c j = 1) ∧
        ∀ j, (c j).natAbs ≤ 2^(28*ell n + 2*(commonBits n * E)) := by
  have count := distinct_lengths (gs := a.lists) hn (convolution n) fun _ hs =>
    (transform_cap a hn hm hd hu hs).2
  obtain ⟨large,space⟩ := room_for_orders hn
  have cap (i : ℕ) (hi : i ∈ needed n a.lists) : i ≤ 2^maxBits n :=
    (trace_lengths a hn hm hd hu ⟨i,hi⟩).2
  intro m w
  obtain ⟨spec,num⟩ := schedule_chosen a hn hm hd hu large (by positivity) space cap
  refine ⟨spec,fun p => (spec p).2.2.1.trans (common_bound count),num,?_⟩
  intro e E he
  obtain ⟨one,small⟩ := Select.coefficients_spec _ m w spec e E he
  refine ⟨one,fun j => (small j).trans ?_⟩
  refine (coefficient_bits (needed n a.lists) (ell_lower _) (le_refl (2^maxBits n)) E).trans ?_
  apply Nat.pow_le_pow_right (by decide)
  have k₂ : 2 ≤ ell n := by
    by_contra! bad
    have := Nat.pow_le_pow_right (by decide : 0 < 2) bad.le
    have := ell_lower n
    omega
  have top : ell n*26+3 ≤ 28*ell n := by omega
  rw [Fintype.card_coe]
  refine Nat.add_le_add top (Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ ?_))
  refine (Nat.add_le_add_left (Nat.mul_le_mul top count) _).trans ?_
  unfold maxBits commonBits
  exact le_of_eq (by ring)

theorem three_run_orders (a : Three n d M) (hn : 513 ≤ n) (hm : M^2 ≤ n)
    (hd : n*r n*ell n ≤ d) (hu : d ≤ n^5) :
    ∃ (m : choices n → ℕ) (w : choices n → needed n a.lists → ℕ),
      (∀ p, Reserved n (2^maxBits n) (lengthAt n a.lists) p.val (m p) (w p)) ∧
      (∀ p, m p ≤ 2^commonBits n) ∧
      (∀ p, let f := charge (paddedAt (w p))
            ((transforms n a.lists).map f).sum + 2*d*(f (2^n)+f (2^(n+1))) ≤ 11620*(n*d)) ∧
      ∀ (e : choices n → ℕ) (E : ℕ), (∀ j, e j ≤ E) →
        ∃ c : choices n → ℤ, (∑ j, ((m j ^ e j : ℕ):ℤ)*c j = 1) ∧
          ∀ j, (c j).natAbs ≤ 2^(28*ell n + 2*(commonBits n * E)) := by
  obtain ⟨spec,cap,charge,coef⟩ := order_code a hn hm hd hu
  exact ⟨_,_,spec,cap,charge,fun e E he => ⟨_,coef e E he⟩⟩

end ThinMatmul.SmoothOrders
