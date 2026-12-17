import ThinMatmul.PackedPoolCoordinates

/-!
# Per-block guarantee in a group of packed batches

At any cut in the execution, one history can supply the size and
another the digit coordinates. Both the initial remainder and the
last rounding are charged against the same ideal return.
-/
namespace ThinMatmul.PackedPool
open ThinMatmul.BlockVariance (parts groups)
variable {B H V b₀ n M l ℓ : Nat} {w v : Moves} {plan : Plan}
  {x y : History} {xs ys : List History}

theorem Fits.at_block (fit : Fits H B V (xs++x::ys)) : 2^B*input x ≤ run H V xs := by
  induction xs generalizing V with
  | nil => exact fit.1
  | cons a xs ih => exact ih fit.2.2

/-- For block histories x and y, the reference crop is taken from x,
and the physical coordinates and estimates below are those of y. -/
structure Checkpoint (H B V : Nat) (x y : History) : Prop where
  ratio : output x * input y = output y * input x
  equal : result H V x = result H V y
  slack : 2^B ≤ V/input y
  room : H*input y < V
  ideal : V ≤ V*output y
  discarded : H*(V*output y - input y*available V (input y) (output y)) < V*output y
  rounding : (H-1)*(V*output y) - H*input y*result H V x < V*output y
  retained : (H-2)*(V*output y) < H*input y*result H V x
  fits : result H V x ≤ available V (input y) (output y)
  coordinates : ∃ pick : Fin (result H V x) → returned V y, Function.Injective pick ∧
    ∀ j, ((outNumbering V y).idx (pick j)).val = j.val

theorem checkpoint (hH : 2 ≤ H) (gap : H < 2^B) (big : 2^B*input y ≤ V)
    (hx : Valid x) (hy : Valid y) (same : Same x y) : Checkpoint H B V x y := by
  obtain ⟨hf,hg⟩ := positive hy
  obtain ⟨ratio,equal⟩ := independent H V hx hy same
  have room := Nat.lt_of_lt_of_le (Nat.mul_lt_mul_of_pos_right gap hf) big
  obtain ⟨keep,fit⟩ := common_crop H V hH hx hy same room
  refine ⟨ratio,equal,(Nat.le_div_iff_mul_le hf).mpr big,room,ideal_lower _ hg,
    (entry_loss hf hg room).2.2,?_,keep,fit,common_coordinates hH hx hy same room⟩
  rw [equal]
  exact (floor_loss (by omega : 0 < H) hf hg room).2

theorem pooled_block (hn : 4 ≤ n) (hm : M^2 ≤ n)
    (hw : Prescribed b₀ n M plan w) (hv : Prescribed b₀ n M plan v)
    (roots : 0 < b₀) (level : l ≤ ℓ) (hℓ : 8 ≤ ℓ) (log : n ≤ 2^ℓ)
    {bands : List Nat} (group : bands ∈ groups n l (2^l*ℓ))
    {before after : List (List Nat)} {block : List Nat}
    (cut : (parts (ℓ^2) bands).reverse = before ++ block::after) :
    let B := b₀*2^l*ℓ^3
    let V := 2^(29*b₀*2^l*ℓ^3)
    let U := run (n^50) V (before.map (blockHistory w l))
    U = run (n^50) V (before.map (blockHistory v l)) ∧
    Checkpoint (n^50) B U (blockHistory w l block) (blockHistory v l block) := by
  have same := common_run hn hm hw hv (n^50) (2^(29*b₀*2^l*ℓ^3)) l before
  refine ⟨same,?_⟩
  have fit := (pooled_group hn hm hv roots level hℓ log group).1
  rw [contraction,cut,List.map_append,List.map_cons] at fit
  have bound := fit.at_block
  rw [← same] at bound
  have gap : n^50 < 2^(b₀*2^l*ℓ^3) := by
    apply Nat.lt_of_le_of_lt (Nat.pow_le_pow_left log _)
    rw [← Nat.pow_mul,Nat.mul_comm ℓ 50]
    apply Nat.pow_lt_pow_right (by decide : 1 < 2)
    apply Nat.lt_of_lt_of_le _ (Nat.le_mul_of_pos_left _ (Nat.mul_pos roots (Nat.two_pow_pos l)))
    have := Nat.pow_le_pow_left hℓ 2
    rw [Nat.pow_succ]
    exact Nat.mul_lt_mul_of_pos_right (by omega) (by omega)
  exact checkpoint (Nat.le_trans (by decide) (Nat.pow_le_pow_left hn _)) gap bound
    (block_stats (hw.trace hn hm) l block).1 (block_stats (hv.trace hn hm) l block).1
    (same_block hw hv l block)

end ThinMatmul.PackedPool
