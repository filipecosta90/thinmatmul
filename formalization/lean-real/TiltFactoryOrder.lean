import TiltFactory
import TrialStation

/-! The same transform-length set is used by every order test and
by the actual compiled jobs, with no change to the tilt. -/
set_option autoImplicit false
set_option maxHeartbeats 930000
set_option maxRecDepth 5400
set_option cleanup.letToHave false
namespace ThinMatmul.BudgetTransfer.Flat.Tilt
open SmoothOrders SingleRun ShortListScale Population Cascade.Compile
open Sweep.Trial
variable {n d N L q s : ℕ}
  (hn : 513 ≤ n) (hd : Φ n ≤ d) (hu : d ≤ n^5)
  (j : Fin (n+1)) (M : ℕ)

theorem depth_guard (p : WideList.Parameters n (Φ n) q s d) (guard : 2^(n*q) ≤ N) :
    2^(n*d) ≤ N := by
  have le : d ≤ q := by
    rw [p.length]
    exact (ScanCost.cutoff_le_iff p.positive.2.1).mpr (Nat.le_mul_of_pos_right _ p.positive.2.1)
  exact (Nat.pow_le_pow_right (by decide) (Nat.mul_le_mul_left _ le)).trans guard

theorem prime_count (sm : n ≤ N) : (primes n).entries.length ≤ N^26+3 := by
  simp only [primes,IntegralPlain.indices,Finset.length_sort,Finset.card_univ,Fintype.card_coe]
  rw [SmoothOrders.choices,Nat.primesLE_eq_filter_range]
  refine (Finset.card_filter_le _ _).trans ?_
  rw [Finset.card_range]
  exact Nat.add_le_add_right (Nat.pow_le_pow_left sm 26) 3

variable (room : 2^(n*d) ≤ 8*N)

include hn hd room in
theorem fifth : 2^commonBits n ≤ (8*N)^5 := by
  have a : n*ell n^2 ≤ d :=
    (Nat.mul_le_mul_left _ (BlockVariance.parameters hn).2.1).trans hd
  refine le_trans ?_ (Nat.pow_le_pow_left room 5)
  rw [← pow_mul,mul_comm (n*d),← mul_assoc,commonBits,mul_assoc 2456]
  exact Nat.pow_le_pow_right (by decide) ((Nat.mul_le_mul_left _ a).trans
    (Nat.mul_le_mul_right _ (by omega)))

def axes :
    let a := trace hn d j M
    Axis (lengthAt n a.lists) (radius N) := by
  intro a
  have dd : n*r n*ell n ≤ d := by rw [mul_assoc]; exact hd
  have count := distinct_lengths (gs:=a.lists) hn (convolution n) fun _ hs =>
    (transform_cap a hn ((choice j M).hm n) dd hu hs).2
  have small := (Sweep.room hn hd room).1
  have le : ell n ≤ 8*N := by
    have := ell_small (show 257 ≤ n by omega)
    omega
  have len : (needed n a.lists).card ≤ 52*(8*N)*(8*N) :=
    count.trans (Nat.mul_le_mul (Nat.mul_le_mul_left _ small) le)
  refine ⟨(Finset.univ : Finset (needed n a.lists)).sort (· ≤ ·),fun i => by simp,?_,?_⟩
  · rw [Finset.length_sort,Finset.card_univ,Fintype.card_coe]
    exact len.trans (by dsimp only [radius];omega)
  intro x
  let b : choices n := ⟨2,Nat.mem_primesLE.mpr ⟨by omega,Nat.prime_two⟩⟩
  obtain ⟨spec,size,_⟩ := order_code a hn ((choice j M).hm n) dd hu
  have e := (spec b).2.2.2.1 x
  have k := e.1.trans ((Nat.le_of_dvd (spec b).1 e.2.2).trans
    ((size b).trans (fifth hn hd room)))
  exact k.trans (by dsimp only [radius];omega)

def prime (L : ℕ) (b : choices n) :
    Run ((header hn d L j M).modulus b) (modulusFee (radius N)) := by
  let a := trace hn d j M
  have dd : n*r n*ell n ≤ d := by rw [mul_assoc]; exact hd
  have sm := (Sweep.room hn hd room).1
  have hi := big hn sm
  have pr := Nat.mem_primesLE.mp b.property
  have count := distinct_lengths (gs:=a.lists) hn (convolution n) fun _ hs =>
    (transform_cap a hn ((choice j M).hm n) dd hu hs).2
  have cap := (common_bound count).trans (fifth hn hd room)
  obtain ⟨spec,size,_⟩ := order_code a hn ((choice j M).hm n) dd hu
  have small : (8*N)^5 ≤ radius N := by dsimp only [radius];omega
  have eq : (header hn d L j M).modulus b =
      Select.modulus (lengthAt n a.lists) n (2^maxBits n) b.val := by
    simp only [header,Header.modulus,get_record]
    rfl
  exact (modulus hi (axes hn hd hu j M room) pr.2 (pr.1.trans hi.cutoff) (cap.trans small)
    (((size b).trans (fifth hn hd room)).trans small) (spec b).1).cast eq.symm

end ThinMatmul.BudgetTransfer.Flat.Tilt
