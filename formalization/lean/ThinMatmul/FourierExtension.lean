import ThinMatmul.MonicTower
import ThinMatmul.FourierTensor

/-!
# Adjoining a prime-power Fourier root

Write Q = p^a and impose the monic relation
1 + X^(Q/p) + ... + X^((p-1)Q/p) = 0 on Q-Q/p coefficients.
The resulting ring is free over its base, with an explicit retraction.
-/

namespace ThinMatmul.Fourier
open Lean.Grind ThinMatmul.Panel ThinMatmul.Monic ThinMatmul.Copies
attribute [local instance] Semiring.natCast
universe u
variable {K : Type u} [CommRing K]

structure Order where
  p : Nat
  a : Nat
  prime : Prime p
  pos : 0 < a
  deriving DecidableEq

namespace Order
variable (q : Order)

def size := q.p ^ q.a
def stride := q.size / q.p
def degree := q.stride * (q.p-1)

theorem prime_pos : 0 < q.p := Nat.lt_trans (by decide) q.prime.1
theorem size_pos : 0 < q.size := Nat.pow_pos q.prime_pos

theorem split : q.stride * q.p = q.size :=
  Nat.div_mul_cancel (by simpa [size] using Nat.pow_dvd_pow q.p q.pos)

theorem stride_pos : 0 < q.stride := by
  by_cases h : q.stride = 0
  · have e := q.split
    rw [h,Nat.zero_mul] at e
    have := q.size_pos
    omega
  · omega

theorem degree_pos : 0 < q.degree :=
  Nat.mul_pos q.stride_pos (by have := q.prime.1; omega)

theorem degree_eq : q.degree = q.size - q.stride := by
  have h : q.degree + q.stride = q.size := by
    rw [degree,← Nat.mul_succ,show (q.p-1).succ = q.p by have := q.prime_pos; omega,q.split]
  omega

theorem degree_le : q.degree ≤ q.size := by rw [degree_eq]; omega

def relation (K : Type u) [CommRing K] : Rule K where
  degree := q.degree
  pos := q.degree_pos
  rhs i := -total (List.range (q.p-1)) (fun j => if q.stride*j = i.val then (1 : K) else 0)

theorem lower (i : Fin (q.relation K).degree) (j : Nat) (hj : j < q.p-1) :
    ((q.relation K).X ^ (q.stride*j)).val i =
    if q.stride*j = i.val then 1 else 0 := by
  let u : Fin (q.relation K).degree := ⟨q.stride*j,Nat.mul_lt_mul_of_pos_left hj q.stride_pos⟩
  change ((q.relation K).X ^ u.val).val i = _
  rw [(q.relation K).X_small]
  simp only [Rule.basis,Fin.ext_iff,u]

theorem vanishes :
    geom ((q.relation K).X ^ q.stride) q.p = 0 := by
  let r := q.relation K
  have e := geom_add (r.X ^ q.stride) (q.p-1) 1
  rw [Nat.sub_add_cancel q.prime_pos,geom_one,Semiring.mul_one,← pow_mul] at e
  rw [e]
  apply r.ext
  funext i
  have low : (geom (r.X ^ q.stride) (q.p-1)).val i =
      total (List.range (q.p-1)) (fun j => if q.stride*j = i.val then (1 : K) else 0) := by
    rw [geom,r.val_total]
    apply total_congr
    intro j hj
    rw [← pow_mul]
    exact q.lower i j (List.mem_range.mp hj)
  rw [r.add_val,low,r.zero_val]
  change _ + (r.X ^ r.degree).val i = 0
  rw [r.X_top]
  exact AddCommGroup.add_neg_cancel _

theorem root : Root q.p q.a (q.relation K).X :=
  ⟨q.prime,q.pos,q.vanishes⟩

end Order
end ThinMatmul.Fourier
