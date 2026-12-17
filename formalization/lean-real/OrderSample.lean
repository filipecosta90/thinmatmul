import OrderSelect

namespace ThinMatmul.SmoothOrders.Select
open Nat Finset
variable {ι : Type} [Fintype ι] {n H : ℕ}

def moduli (L : ι → ℕ) (n H : ℕ) (p : choices n) := modulus L n H p.val
def padding (L : ι → ℕ) (n H : ℕ) (p : choices n) := lengths L n H p.val

theorem sample (L : ι → ℕ) (hn : 2 ≤ n) (hh : 0 < H)
    (room : (n^4+1)*n^4*H ≤ 2^(n^4)) (span : ∀ i, n^22 ≤ L i ∧ L i ≤ H) :
    let k := (n-1).log2+1
    (∀ j, Reserved n H L j.val (moduli L n H j) (padding L n H j)) ∧
    (∀ j i, (padding L n H j i).primeFactors.card*k ≤ Nat.log 2 (L i)+(26*k+2)*k) := by
  intro k
  have get (j : choices n) := selected (mem_primesLE.mp j.property).2 hn hh room span
  refine ⟨fun j => (get j).1,fun j i => ?_⟩
  have pos := (show 0 < n^22 by positivity).trans_le (span i).1
  exact (Nat.mul_le_mul_right k ((get j).2 i)).trans
    (digits_weight (ell_bounds hn).2 (ell_bounds hn).1 pos)

end ThinMatmul.SmoothOrders.Select
