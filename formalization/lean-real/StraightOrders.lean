import StraightTicket
import IntegralPlain

namespace ThinMatmul.Aspect.Scale
open SmoothOrders SingleRun IntegralPlain IntegralList GroupedCopies
open Population (ell ell_lower ell_pos)
open PackedHistory (lengths)
open Finset
noncomputable section
variable {n I x y z : ℕ} {gs : Lists}

private theorem exp_bound {k : Nat} (hn : 0 < n) (h : k ≤ 24*n*ell n) :
    20*ell n+2+40*ell n*k ≤ 1000*n*(ell n)^2 := by
  have p := ell_pos n
  have h₁ : ell n ≤ n*(ell n)^2 := Nat.le_trans
    (Nat.le_self_pow (by decide : 2 ≠ 0) _) (Nat.le_mul_of_pos_left _ hn)
  have e := Nat.mul_le_mul_left (40*ell n) h
  rw [show 40*ell n*(24*n*ell n) = 960*(n*(ell n)^2) by
    rw [Nat.pow_two,show 960=40*24 by decide]; ac_rfl] at e
  rw [Nat.mul_assoc 1000]
  omega


def Brief (n : ℕ) (gs : Lists) := ∀ l ∈ gs, l.length ≤ 24*n*ell n

theorem cap_call (hn : 513 ≤ n) (groups : Brief n gs) {s : ℕ}
    (hs : s ∈ transforms n gs) :
    s ≤ 2^maxBits n ∧ (s ≠ 1 → ∃ k ≤ 24*n*ell n, ∃ b : Bool, s = convolution n k b) := by
  obtain ⟨l,h,mem⟩ := List.mem_flatMap.mp hs
  obtain ⟨x,i,rfl⟩ := call_index mem
  have size : lengths (radix n) l x i ≤ 24*n*ell n :=
    Nat.le_trans List.countP_le_length (groups _ h)
  refine ⟨?_,fun ne => ⟨_,size,_,formula ne⟩⟩
  have lo : out n l x i ≤ PackedReserve.reserve n (out n l) x i := Nat.le_add_right _ _
  apply Nat.le_trans (Nat.le_trans lo (bar_bound n l x i))
  rw [left,PackedRestriction.sizes,radix,← Nat.pow_mul,← Nat.pow_add]
  exact Nat.pow_le_pow_right (by decide) (exp_bound (by omega) size)



local instance : DecidableEq (Target I x y z).X :=
  inferInstanceAs (DecidableEq (GroupedRect.Combine.Block I x y))

theorem compile_orders {B : Budget} {H : Prop} (hn : 513 ≤ n) (groups : Brief n gs)
    (make : ∀ (p : choices n) (m : ℕ) (w : needed n gs → ℕ),
      Reserved n (2^maxBits n) (lengthAt n gs) p.val m w → m ≤ 2^commonBits n →
      Nonempty (Source B I x y z m) ∧ H) :
    H ∧ ∃ ps : List (Piece (Target I x y z)), Compiled n B ps := by
  classical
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
    simp only [needed,mem_insert,mem_erase,List.mem_toFinset] at hi
    rcases hi with rfl|rfl|⟨_,hit⟩
    · exact Nat.pow_le_pow_right (by decide) (by omega)
    · exact Nat.pow_le_pow_right (by decide) high
    · exact (cap_call hn groups hit).1
  have rg (i : needed n gs) : n^22 ≤ lengthAt n gs i ∧ lengthAt n gs i ≤ 2^maxBits n :=
    ⟨transform_lower (ell_lower _) large (needed_shape i.property),cap _ i.property⟩
  obtain ⟨m,w,spec,bez⟩ := integral_reservations _ (by omega : 2 ≤ n) (by positivity) space rg
  have size (p) := (spec p).2.2.1.trans (common_bound count)
  let u : choices n := ⟨2,Nat.mem_primesLE.mpr ⟨by omega,Nat.prime_two⟩⟩
  refine ⟨(make u (m u) (w u) (spec u) (size u)).2,?_⟩
  let D := fun j => Classical.choice (make j (m j) (w j) (spec j) (size j)).1
  obtain ⟨c,one,small⟩ := bez (fun j => (D j).exponent) B.exponent (fun j => (D j).power)
  refine ⟨_,compile m D (fun j => ⟨(spec j).1,size j⟩) c one (fun j => (small j).trans ?_)⟩
  unfold bezoutBits
  refine (coefficient_bits (needed n gs) (ell_lower _) (le_refl (2^maxBits n)) B.exponent).trans ?_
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


end
end ThinMatmul.Aspect.Scale
