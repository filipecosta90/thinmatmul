import ThinMatmul.PackedPoolInterval
import ThinMatmul.BlockVarianceGroups

/-!
# A fixed initial reserve on the dyadic group partition

Use the actual partition into groups of σ intervals and blocks of
at most ℓ² intervals. For any traces obeying the per-move bounds,
K' = 29 suffices for every pair. The estimate is independent of
the assignment of exchanges to roots.
-/
namespace ThinMatmul.PackedPool
open ThinMatmul.BlockVariance (parts parts_count parts_short parts_flat groups)
open ThinMatmul.Dyadic (Pair)
variable {b₀ n ℓ l : Nat} {w : Pair → Bool → Choice}

def blockHistory (w : Pair → Bool → Choice) (l : Nat) (bands : List Nat) : History :=
  bands.flatMap (intervalHistory w l)

def groupHistory (w : Pair → Bool → Choice) (l ℓ : Nat) (bands : List Nat) :=
  (parts (ℓ^2) bands).map (blockHistory w l)

theorem block_stats (trace : Trace b₀ w) (l : Nat) (bands : List Nat) :
    Valid (blockHistory w l bands) ∧ Small (l+2) (blockHistory w l bands) ∧
    (blockHistory w l bands).length ≤ 4*b₀*2^l*bands.length ∧
    exchanges (blockHistory w l bands) ≤ 4*b₀*bands.length := by
  induction bands with
  | nil => simp [blockHistory,Valid,Small,exchanges]
  | cons b bands ih =>
    obtain ⟨a,c,z,g⟩ := interval_stats trace l b
    obtain ⟨ap,cp,zp,gp⟩ := ih
    refine ⟨a.join ap,c.join cp,?_⟩
    change (intervalHistory w l b ++ blockHistory w l bands).length ≤ _ ∧
      exchanges (intervalHistory w l b ++ blockHistory w l bands) ≤ _
    rw [List.length_append,exchanges_append,List.length_cons,Nat.mul_succ,Nat.mul_succ (4*b₀)]
    omega

theorem total_exchanges (trace : Trace b₀ w) (l : Nat) (blocks : List (List Nat)) :
    ((blocks.map (blockHistory w l)).map exchanges).sum ≤ 4*b₀*blocks.flatten.length := by
  induction blocks with
  | nil => simp
  | cons bands blocks ih =>
    rw [List.map_cons,List.map_cons,List.sum_cons,List.flatten_cons,List.length_append,Nat.mul_add]
    exact Nat.add_le_add (block_stats trace l bands).2.2.2 ih

theorem group_length (level : l ≤ ℓ) (hℓ : 0 < ℓ) {bands : List Nat}
    (group : bands ∈ groups n l (2^l*ℓ)) : bands.length ≤ 2^l*ℓ := by
  rcases List.mem_cons.mp group with e|e
  · rw [e,List.length_take]
    exact Nat.le_trans (Nat.min_le_left _ _)
      (Nat.le_trans level (Nat.le_mul_of_pos_left _ (Nat.pow_pos (by decide))))
  · exact parts_short (Nat.mul_pos (Nat.pow_pos (by decide)) hℓ) _ _ e

theorem group_stats (trace : Trace b₀ w) (level : l ≤ ℓ) (hℓ : 0 < ℓ)
    {bands : List Nat} (group : bands ∈ groups n l (2^l*ℓ)) :
    let xs := groupHistory w l ℓ bands
    (∀ x ∈ xs, Valid x ∧ Small (l+2) x ∧ (l+2)*x.length ≤ 12*(b₀*2^l*ℓ^3)) ∧
    (xs.map exchanges).sum ≤ 4*b₀*(2^l*ℓ) ∧
    xs.length ≤ 2^l*ℓ + ℓ^2 := by
  have len := group_length level hℓ group
  have h₂ := Nat.pow_pos (n:=2) hℓ
  refine ⟨?_,?_,?_⟩
  · intro x hx
    obtain ⟨bs,hbs,rfl⟩ := List.mem_map.mp hx
    have short := parts_short h₂ _ _ hbs
    obtain ⟨ok,small,num,_⟩ := block_stats trace l bs
    refine ⟨ok,small,?_⟩
    apply Nat.le_trans (Nat.mul_le_mul (show l+2 ≤ 3*ℓ by omega)
      (Nat.le_trans num (Nat.mul_le_mul_left _ short)))
    rw [Nat.pow_succ ℓ 2,show 12 = 3*4 by decide]
    exact Nat.le_of_eq (by ac_rfl)
  · have e := total_exchanges trace l (parts (ℓ^2) bands)
    rw [parts_flat h₂] at e
    exact Nat.le_trans e (Nat.mul_le_mul_left _ len)
  · have e := parts_count h₂ bands
    have := Nat.le_mul_of_pos_right (parts (ℓ^2) bands).length h₂
    rw [groupHistory,List.length_map]
    omega

theorem group_reserve_order {xs : List History} (trace : Trace b₀ w) (roots : 0 < b₀) (level : l ≤ ℓ)
    (hℓ : 8 ≤ ℓ) (hn : 2 ≤ n) (log : n ≤ 2^ℓ)
    {bands : List Nat} (group : bands ∈ groups n l (2^l*ℓ))
    (order : xs.Perm (groupHistory w l ℓ bands)) :
    let B := b₀*2^l*ℓ^3
    let V := 2^(29*b₀*2^l*ℓ^3)
    Fits (n^50) B V xs ∧ 2^(B+12*B) ≤ run (n^50) V xs := by
  let B := b₀*2^l*ℓ^3
  have pos : 0 < ℓ := by omega
  have r := Nat.pow_pos (n:=l) (by decide : 0 < 2)
  obtain ⟨per,ex,count⟩ := group_stats trace level pos group
  rw [← order.length_eq] at count
  rw [← (order.map exchanges).sum_nat] at ex
  have sq : ℓ^2 ≤ ℓ^3 := Nat.pow_le_pow_right pos (by decide)
  have top : ℓ^3 ≤ B := Nat.le_mul_of_pos_left _ (Nat.mul_pos roots r)
  have band : 2^l*ℓ ≤ B :=
    Nat.le_trans (Nat.mul_le_mul (Nat.le_mul_of_pos_left _ roots) (Nat.le_self_pow (by decide) _))
      (Nat.le_refl _)
  have large : 50*ℓ < B := by
    have s := Nat.pow_le_pow_left hℓ 2
    have t := Nat.mul_lt_mul_of_pos_right (show 50 < ℓ^2 by omega) pos
    rw [← Nat.pow_succ] at t
    exact Nat.lt_of_lt_of_le t top
  apply paper_reserve hn log large (fun x h => per x (order.mem_iff.mp h))
  have work := Nat.mul_le_mul (show l+2 ≤ 3*ℓ by omega) ex
  have bound : 3*ℓ*(4*b₀*(2^l*ℓ)) ≤ 12*B := by
    apply Nat.le_trans _ (Nat.mul_le_mul_left 12 (Nat.mul_le_mul_left (b₀*2^l) sq))
    rw [Nat.pow_two,show 12 = 3*4 by decide]
    exact Nat.le_of_eq (by ac_rfl)
  rw [Nat.mul_assoc 29 b₀,Nat.mul_assoc 29]
  omega

theorem group_reserve (trace : Trace b₀ w) (roots : 0 < b₀) (level : l ≤ ℓ)
    (hℓ : 8 ≤ ℓ) (hn : 2 ≤ n) (log : n ≤ 2^ℓ)
    {bands : List Nat} (group : bands ∈ groups n l (2^l*ℓ)) :
    let B := b₀*2^l*ℓ^3
    let V := 2^(29*b₀*2^l*ℓ^3)
    let xs := groupHistory w l ℓ bands
    Fits (n^50) B V xs ∧ 2^(B+12*B) ≤ run (n^50) V xs := by
  exact group_reserve_order trace roots level hℓ hn log group (List.Perm.refl _)

end ThinMatmul.PackedPool
