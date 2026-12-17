import RationalStopWork
import TraceBudget

/-! Clearing all denominators may multiply the values. Its effect
on the bit width is additive in the lengths of the input rationals. -/
namespace ThinMatmul.RationalStop.Integer
open Cascade.Compile (sum_bounded)
open WindowPower WeightedScan
variable {S : Type} {R : ℕ} {γ : ℚ}

def Precise (R : ℕ) (x : ℚ) := x.num.natAbs ≤ R ∧ x.den ≤ R

theorem cleared {x : ℚ} (hx : Precise R x) {m e : ℕ} (h : m ≤ 2^e) :
    (clear m x).natAbs ≤ 2^(R+e) := by
  rw [clear,Int.natAbs_mul,Int.natAbs_natCast,pow_add]
  exact Nat.mul_le_mul (hx.1.trans Nat.lt_two_pow_self.le) ((Nat.div_le_self ..).trans h)

theorem prod_upper (xs : List S) (r : S → ℚ)
    (h : ∀ x ∈ xs, Precise R (r x)) :
    (xs.map fun i => (r i).den).prod ≤ 2^(R*xs.length) := by
  induction xs with
  | nil => simp
  | cons x xs ih =>
    rw [List.map_cons,List.prod_cons,List.length_cons,mul_add,mul_one,add_comm,pow_add]
    exact Nat.mul_le_mul ((h _ List.mem_cons_self).2.trans Nat.lt_two_pow_self.le)
      (ih fun i hi => h i (List.mem_cons_of_mem _ hi))

def axisBits (R m : ℕ) := (m+1)+(R+(R*m+R))

theorem axis_bound (s : Schedule S) (r : S → ℚ) (g : Precise R γ)
    (h : ∀ x ∈ s.entries, Precise R (r x)) :
    (axis s r γ).height s ≤ 2^axisBits R s.size := by
  have k : common s r * γ.den ≤ 2^(R*s.size+R) := by
    rw [pow_add]
    exact Nat.mul_le_mul (prod_upper _ _ h) (g.2.trans Nat.lt_two_pow_self.le)
  have sub := sum_bounded s.entries (fun x => ((axis s r γ).step x).natAbs)
    (fun x hx => cleared (h x hx) k)
  unfold Axis.height axisBits
  rw [pow_add]
  refine (Nat.add_le_add (cleared g k) sub).trans ?_
  rw [add_comm,← Nat.succ_mul]
  exact Nat.mul_le_mul_right _ Nat.lt_two_pow_self.le

def scoreBits (R m b t : ℕ) := b + (axisBits R m + 1) + 2 + ((t+1)+1)

theorem score_width (s : Schedule S) (t n : ℕ) (bs : List (Band S ℚ)) (g : Precise R γ)
    (h : ∀ b ∈ bs, ∀ v i, i ∈ s.entries → Precise R (Cutoff.score (b.z n) γ v i)) :
    bits s (bs.map (panel s γ n)) t ≤ scoreBits R s.size bs.length t := by
  let ps := bs.map (panel s γ n)
  have per (p : Panel S) (hp : p ∈ ps) :
      (p.scores true).height s + (p.scores false).height s ≤ 2^(axisBits R s.size + 1) := by
    obtain ⟨b,hb,rfl⟩ := List.mem_map.mp hp
    rw [pow_succ,mul_two]
    exact Nat.add_le_add (axis_bound s _ g (h b hb true)) (axis_bound s _ g (h b hb false))
  have bill := sum_bounded ps _ per
  have len : ps.length ≤ 2^bs.length := by rw [show ps.length = bs.length from List.length_map _]; exact Nat.lt_two_pow_self.le
  have hi := bill.trans (Nat.mul_le_mul_right _ len)
  rw [← pow_add] at hi
  have q : (height s ps).log2 < bs.length+(axisBits R s.size+1)+2 := by
    apply (Nat.log2_lt (by unfold height;omega : height s ps ≠ 0)).mpr
    rw [pow_add _ _ 2]
    have := Nat.two_pow_pos (bs.length+(axisBits R s.size+1))
    unfold height
    omega
  exact Nat.add_le_add (Nat.succ_le_of_lt q) (Nat.succ_le_succ (Nat.log2_le_self _))

end ThinMatmul.RationalStop.Integer
