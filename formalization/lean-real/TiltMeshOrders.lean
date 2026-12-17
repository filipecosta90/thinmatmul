import StraightOrders
import StraightSourceCode

/-! The common Fourier order selector for any list of grouped asymmetric loans. -/
set_option autoImplicit false
set_option maxHeartbeats 1400000
set_option maxRecDepth 5300
set_option cleanup.letToHave false
namespace ThinMatmul.Aspect.Scale
open SmoothOrders SingleRun IntegralPlain IntegralList GroupedCopies
open Population (ell ell_lower ell_pos)
open GroupedRect.Combine (Batch)
namespace Engine
variable {n I x y k C d : ℕ} {gs : Lists}
local instance : DecidableEq (Target I x y k).X :=
  inferInstanceAs (DecidableEq (GroupedRect.Combine.Block I x y))

def moduli (n : ℕ) (gs : Lists) :=
  Select.moduli (lengthAt n gs) n (2^maxBits n)

def padding (n : ℕ) (gs : Lists) :=
  Select.padding (lengthAt n gs) n (2^maxBits n)

theorem orders (hn : 513 ≤ n) (groups : Brief n gs) :
    (∀ j, Reserved n (2^maxBits n) (lengthAt n gs) j.val (moduli n gs j) (padding n gs j)) ∧
    (∀ j, moduli n gs j ≤ dim n) ∧
    ∀ (e : choices n → ℕ) (E : ℕ), (∀ j, e j ≤ E) →
      let c := Select.coefficients (moduli n gs) e
      (∑ j, ((moduli n gs j ^ e j : ℕ):ℤ)*c j = 1) ∧
        ∀ j, (c j).natAbs ≤ 2^(28*ell n + 2*(commonBits n * E)) := by
  have count := distinct_lengths (gs := gs) hn (convolution n) fun _ hs =>
    (cap_call hn groups hs).2
  obtain ⟨large,space⟩ := room_for_orders hn
  have k := ell_pos n
  have high : n+1 ≤ maxBits n := by
    unfold maxBits
    have := Nat.le_mul_of_pos_right (1000*n) (show 0 < (ell n)^2 by positivity)
    omega
  have cap : ∀ i ∈ needed n gs, i ≤ 2^maxBits n := by
    intro i hi
    simp only [needed,Finset.mem_insert,Finset.mem_erase,List.mem_toFinset] at hi
    rcases hi with rfl|rfl|⟨_,hit⟩
    · exact Nat.pow_le_pow_right (by decide) (by omega)
    · exact Nat.pow_le_pow_right (by decide) high
    · exact (cap_call hn groups hit).1
  have rg (i : needed n gs) : n^22 ≤ lengthAt n gs i ∧ lengthAt n gs i ≤ 2^maxBits n :=
    ⟨transform_lower (ell_lower _) large (needed_shape i.property),cap _ i.property⟩
  have spec := (Select.sample _ (by omega : 2 ≤ n) (by positivity) space rg).1
  refine ⟨spec,fun j => (spec j).2.2.1.trans (common_bound count),?_⟩
  intro e E he
  obtain ⟨one,small⟩ := Select.coefficients_spec _ (moduli n gs) (padding n gs) spec e E he
  refine ⟨one,fun j => (small j).trans ?_⟩
  refine (coefficient_bits (needed n gs) (ell_lower _) (le_refl (2^maxBits n)) E).trans ?_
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

end Engine
end ThinMatmul.Aspect.Scale
