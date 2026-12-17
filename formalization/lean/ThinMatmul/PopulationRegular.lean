import ThinMatmul.MultiSafe
import ThinMatmul.PopulationJob

/-! Local parameter bounds, independent of the number of full groups. Sufficient copies and dot coordinates follow backwards
from the positive final dimensions. -/
namespace ThinMatmul.MultiState
open ThinMatmul.Population ThinMatmul.Interpolate
universe u
variable {K : Type u} {s L n k : Nat} {G H : Config s}

structure RegularBatch (L n k l p a b c r d m v : Nat) (w : Labels l) : Prop where
  mpos : 0 < m
  npos : 0 < v
  bpos : 0 < b
  cpos : 0 < c
  length : l ≤ L
  digits : n*d ≤ 2*l
  order : m+v-1 ≤ 2^n + 2^(n+k)
  split : (p+1)*(b+r+a) ≤ (4*2^n)^2
  room : m^d ≤ (typeWords w).length

def History.Regular {G H : Config s} : History K G H → Nat → Nat → Nat → Prop
  | .stay _, _, _, _ => True
  | @batch _ _ l _ _ _ _ _ p a b c d m v r _ _ _ _ _ _ w _, L, n, k =>
      RegularBatch L n k l p a b c r d m v w
  | .thenDo f g, L, n, k => f.Regular L n k ∧ g.Regular L n k
  | .turn f, L, n, k => f.Regular L n k
  | .reflect f, L, n, k => f.Regular L n k

theorem regular_job (J : Job) {a b c : Nat} (valid : J.move.Valid)
    (size : mult J.move J.early * J.move.h = b+c+a) (hb : 0 < b) (hc : 0 < c)
    (hl : J.size ≤ L) (hi : J.move.before ≤ 2^n) :
    RegularBatch L n k J.size J.p a b c J.move.h (J.digits n) (2^n)
      (outputLength n k J.reads) J.word := by
  refine ⟨Nat.pow_pos (by decide),Nat.pow_pos (by decide),hb,hc,hl,digits_le ..,
    ?_,?_,digit_room ..⟩
  · have e : outputLength n k J.reads ≤ 2^(n+k) := by
      unfold outputLength
      apply Nat.pow_le_pow_right (by decide)
      split <;> omega
    omega
  · have hp := (mult_range valid J.early).2.2
    have hs := Nat.mul_le_mul_right J.move.h hp
    rw [size,Nat.mul_assoc] at hs
    have hm := Nat.le_mul_of_pos_right (mult J.move J.early) valid.2
    have ht := (ThinMatmul.Dyadic.Pair.moves valid).1
    rw [(Job.p_spec valid).2,Nat.pow_two]
    unfold Dyadic.Pair.before at *
    exact Nat.mul_le_mul (by omega) (by omega)

end ThinMatmul.MultiState
