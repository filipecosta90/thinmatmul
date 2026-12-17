import ThinMatmul.MultiTensor

/-! Move each finite sum through the tensor on its own leg.
In particular an intermediate word is shared by all three maps
only through the coefficient tensor on that intermediate space. -/
namespace ThinMatmul.MultiTensor
open Lean.Grind ThinMatmul.ScanCircuit ThinMatmul.PacketRecovery
universe u
variable {K : Type u} [CommRing K] {A B C : Tensor K} {I J : Type}

theorem congr_sum (l : List I) {f g : I → K} (eq : ∀ i ∈ l, f i = g i) :
    sumOn l f = sumOn l g := congrArg List.sum (List.map_congr_left eq)

theorem mul_sum (l : List I) (a : K) (f : I → K) :
    a * sumOn l f = sumOn l (fun i => a * f i) := (sumOn_mul ..).symm

theorem sum_mul (l : List I) (f : I → K) (a : K) :
    sumOn l f * a = sumOn l (fun i => f i * a) := by
  rw [CommSemiring.mul_comm, mul_sum]
  exact congr_sum _ fun _ _ => CommSemiring.mul_comm ..

theorem through (l : List I) (m : List J) (f : I → J → K) (c : J → K) :
    sumOn l (fun i => sumOn m (fun j => c j * f i j)) =
    sumOn m (fun j => c j * sumOn l (fun i => f i j)) := by
  rw [packet_swap (fun i j => c j * f i j)]
  simp only [sumOn_mul]

namespace Tensor
variable (T : Tensor K)

theorem left_sum (s : List I) (c : I → K) (f : I → T.X → K)
    (r : T.Y → K) (o : T.Z → K) :
    T.form (fun x => sumOn s (fun i => c i * f i x)) r o =
      sumOn s (fun i => c i * T.form (f i) r o) := by
  unfold form
  simp only [mul_sum, sum_mul]
  rw [packet_swap (fun i x => sumOn T.ys (fun y => sumOn T.zs (fun z =>
    c i * (T.coeff x y z * (f i x * r y * o z)))))]
  apply congr_sum
  intro x _
  rw [packet_swap (fun i y => sumOn T.zs (fun z =>
    c i * (T.coeff x y z * (f i x * r y * o z))))]
  apply congr_sum
  intro y _
  rw [packet_swap (fun i z => c i * (T.coeff x y z * (f i x * r y * o z)))]
  exact congr_sum _ fun _ _ => congr_sum _ fun _ _ => by grind

theorem right_sum (s : List I) (c : I → K) (f : I → T.Y → K)
    (l : T.X → K) (o : T.Z → K) :
    T.form l (fun y => sumOn s (fun i => c i * f i y)) o =
      sumOn s (fun i => c i * T.form l (f i) o) := by
  unfold form
  simp only [mul_sum, sum_mul]
  rw [packet_swap (fun i x => sumOn T.ys (fun y => sumOn T.zs (fun z =>
    c i * (T.coeff x y z * (l x * f i y * o z)))))]
  apply congr_sum
  intro x _
  rw [packet_swap (fun i y => sumOn T.zs (fun z =>
    c i * (T.coeff x y z * (l x * f i y * o z))))]
  apply congr_sum
  intro y _
  rw [packet_swap (fun i z => c i * (T.coeff x y z * (l x * f i y * o z)))]
  exact congr_sum _ fun _ _ => congr_sum _ fun _ _ => by grind

theorem out_sum (s : List I) (c : I → K) (f : I → T.Z → K)
    (l : T.X → K) (r : T.Y → K) :
    T.form l r (fun z => sumOn s (fun i => c i * f i z)) =
      sumOn s (fun i => c i * T.form l r (f i)) := by
  unfold form
  simp only [mul_sum]
  rw [packet_swap (fun i x => sumOn T.ys (fun y => sumOn T.zs (fun z =>
    c i * (T.coeff x y z * (l x * r y * f i z)))))]
  apply congr_sum
  intro x _
  rw [packet_swap (fun i y => sumOn T.zs (fun z =>
    c i * (T.coeff x y z * (l x * r y * f i z))))]
  apply congr_sum
  intro y _
  rw [packet_swap (fun i z => c i * (T.coeff x y z * (l x * r y * f i z)))]
  exact congr_sum _ fun _ _ => congr_sum _ fun _ _ => by grind
end Tensor

theorem Maps.apply {f : Maps A B} (valid : f.Valid)
    (l : B.X → K) (r : B.Y → K) (o : B.Z → K) :
    A.form (fun x => sumOn B.xs (fun i => l i * f.left i x))
      (fun y => sumOn B.ys (fun j => r j * f.right j y))
      (fun z => sumOn B.zs (fun k => o k * f.out k z)) = B.form l r o := by
  rw [Tensor.left_sum]
  conv => rhs; unfold Tensor.form
  apply congr_sum
  intro i hi
  rw [Tensor.right_sum, mul_sum]
  apply congr_sum
  intro j hj
  rw [Tensor.out_sum, mul_sum, mul_sum]
  apply congr_sum
  intro k hk
  rw [valid i hi j hj k hk]
  grind

theorem Maps.Valid.comp {f : Maps A B} {g : Maps B C}
    (hf : f.Valid) (hg : g.Valid) : (f.comp g).Valid := by
  intro i hi j hj k hk
  exact (Maps.apply hf _ _ _).trans (hg i hi j hj k hk)

end ThinMatmul.MultiTensor
