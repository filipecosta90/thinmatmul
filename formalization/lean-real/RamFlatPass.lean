import RamFlatRoutingCost

/-! The total cost of tabulating all the grouped routes in the archive. -/
namespace ThinMatmul.WordRAM.Flat
open Straight
set_option exponentiation.threshold 262144

variable {a b c d : ℕ}

theorem envelope_next {s m : ℕ} (d : ℕ) (le : s ≤ m) :
    envelope d s ≤ envelope (d+1) m := by
  refine (envelope_mono d le).trans ?_
  exact Nat.mul_le_mul_right _ (Nat.mul_le_mul
    (Nat.pow_le_pow_right (by unfold growth;decide) (Nat.le_succ _))
    (Nat.pow_le_pow_right (Nat.succ_pos m) (by omega)))

namespace Archive

def routing {a b c d : ℕ} : Archive a b c d → ℕ
  | .start .. => 0
  | .step prev L hi hx hk hu hv _ _ =>
    let p := replay prev
    letI := p.eq
    prev.routing + if hp : 0 < p.P.products then L.routing p.P hp hi hx hk hu hv else 0

def share (d s : ℕ) := 512000 * (envelope d s + s + 1)^11

theorem routing_bound (s : Script a b c d) : (extract s).routing ≤ d * share d (extract s).size := by
  induction s with
  | vector => simp [extract,routing]
  | @stage a b c d N M I x y k r e u v prev F B ok left right out hi hx hk hu hv rows inner ha hb hc ih =>
    rw [extract,routing,replay_exact]
    have hp := positive prev.emit.P prev.emit.ok ha hb hc
    rw [dite_eq_left (show 0 < (named prev.emit).P.products from hp),Nat.succ_mul,size]
    have small : (extract prev).size ≤ N+M+(frame F B).size+(extract prev).size := Nat.le_add_left ..
    have big := envelope_next d small
    apply Nat.add_le_add
    · exact ih.trans (Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _
        (Nat.pow_le_pow_left (Nat.add_le_add_right (Nat.add_le_add big small) _) _)))
    · let _ : DecidableEq (named prev.emit).P.W := (named prev.emit).eq
      apply ((frame F B).routing_bound (named prev.emit).P hp hi hx hk hu hv).trans
      exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_left
        (Nat.add_le_add_right (Nat.add_le_add ((expanded prev).trans big) (by omega)) _) _)

end Archive
end ThinMatmul.WordRAM.Flat
