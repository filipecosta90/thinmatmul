import ChainStageLegs

/-! Space for a single spare digit, on all active quotient coordinates,
tags, reserved Fourier wires and spectators at once. -/
namespace ThinMatmul.ChainRows
open IntegralAlgebra
open PackedRestriction (Slot Dimensions Wire wires tags tags_nd box)
open PackedReserve (Within)
open PackedHistory (Batch all)
open PackedFourier (Ticket auxOn played)
open PackedBranch (Shapes Dots Job Group batches config times volume finalDots)
open SingleRun (Three columns radix)
open SingleRun.Spare (reserved)
open SmoothOrders (Reserved needed lengthAt paddedAt commonBits)
open IntegralAlgebra.ColumnX (grid padded)
open IntegralAlgebra.BodyColumns (Grid)
open Body (wiresOf staged)
open PackedDigit (cross cross_length)
open MultiState (schedule schedule_nd Shape)
open scoped Classical
noncomputable section
variable {m n D I Q t H M p s : ℕ} {hm : 0 < m}
  {a : Three n D M} {ts : List Ticket} {F G : Shapes (2*D)} {w : needed n a.lists → ℕ}
  (b₀ : Prepared n D M a ts F G)
  (res : Reserved n H (lengthAt n a.lists) p m w)
  {bs : List (List Job)} {V : Dots} {U W : Shapes t}
  (g : Group t s bs V U W) (pos : 0 < s)
  (hl : batches bs ∈ a.lists) (small : m ≤ 2^commonBits n)
  (reader : Group.Reader (K res.1))


open Initial (radius reserve)

include b₀ in
theorem stage_slots (bs : List (List Job)) (V : Dots) (U : Shapes t) (I u : ℕ) {N : ℕ}
    (room : padded n D * u * (schedule I (V 2) (V 1) (Shape.x ∘ U)).length ≤ N) :
    (radius n + 1) * (radius n ^ (reserve n D - 1) * u *
      ((inputsx I V U bs n).length * ((tags (radix n) (batches bs)).length *
        (wires (grid n (batches bs)) (columns (radix n) (batches bs))).length))) ≤ N := by
  have hn := b₀.hn
  have hr : 0 < reserve n D := Nat.mul_pos (ColumnX.positive b₀)
    (Nat.mul_pos (Population.mesh_size (by omega : 257 ≤ n)).1 (Population.ell_pos n))
  have pad : (radius n+1)*radius n^(reserve n D-1) ≤ padded n D := by
    refine (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (Nat.le_add_right _ 1) _)).trans ?_
    rw [← pow_succ',Nat.sub_add_cancel hr]
    exact le_rfl
  let l := batches bs
  have le := GroupSize.local_le (q:=(wiresOf (radix n) l (grid n l)
      (columns (radix n) l)).length) I (V 2) (V 1) (Shape.x ∘ U)
      (wiresOf (radix n) l (grid n l) (columns (radix n) l)) le_rfl
  rw [cross_length] at le
  rw [wiresOf,cross_length] at le
  rw [← Nat.mul_assoc (radius n+1),← Nat.mul_assoc (radius n+1)]
  unfold inputsx
  rw [wiresOf,cross_length]
  exact le_trans (Nat.mul_le_mul (Nat.mul_le_mul_right u pad) le) room

end
end ThinMatmul.ChainRows
