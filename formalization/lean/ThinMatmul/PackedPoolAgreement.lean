import ThinMatmul.PackedPoolPolicy

/-!
# A common crop on every ranked history

The dyadic groups are listed from the smallest interval up.
Execute their blocks in reverse order for the contraction. All
operations within a single block enter one pooled digit product.
-/
namespace ThinMatmul.PackedPool
open ThinMatmul.BlockVariance (parts groups)
open ThinMatmul.Dyadic
variable {b₀ n M l ℓ : Nat} {w v : Moves} {plan : Plan}

theorem same_flatMap {I : Type} (is : List I) (f g : I → History)
    (h : ∀ i ∈ is, Same (f i) (g i)) : Same (is.flatMap f) (is.flatMap g) := by
  induction is with
  | nil => exact fun _ _ => rfl
  | cons i is ih =>
    exact (h _ List.mem_cons_self).append (ih fun j hj => h _ (List.mem_cons_of_mem i hj))

theorem same_block (hw : Prescribed b₀ n M plan w) (hv : Prescribed b₀ n M plan v)
    (l : Nat) (bands : List Nat) :
    Same (blockHistory w l bands) (blockHistory v l bands) := by
  apply same_flatMap
  intro b _
  apply same_flatMap
  intro q hq
  obtain ⟨lo,_,h⟩ := band_range hq
  have qv : q.Valid := ⟨by have := visits_pos b l; omega,h.symm ▸ stride_pos b l⟩
  exact (realized_same (hw _ qv false).2.2 (hv _ qv false).2.2 _).append
    (realized_same (hw _ qv true).2.2 (hv _ qv true).2.2 _)

/-- The ending dot agrees after *every* list of blocks, hence in
particular on any prefix. Equal incoming digit products are not needed. -/
theorem run_independent {I : Type} (H V : Nat) (is : List I) (f g : I → History)
    (ok : ∀ i ∈ is, Valid (f i) ∧ Valid (g i) ∧ Same (f i) (g i)) :
    run H V (is.map f) = run H V (is.map g) := by
  induction is generalizing V with
  | nil => rfl
  | cons i is ih =>
    obtain ⟨a,b,c⟩ := ok i List.mem_cons_self
    rw [List.map_cons,List.map_cons,run,run,(independent H V a b c).2]
    exact ih _ (fun j hj => ok j (List.mem_cons_of_mem i hj))

theorem common_run (hn : 4 ≤ n) (hm : M^2 ≤ n)
    (hw : Prescribed b₀ n M plan w) (hv : Prescribed b₀ n M plan v)
    (H V l : Nat) (blocks : List (List Nat)) :
    run H V (blocks.map (blockHistory w l)) = run H V (blocks.map (blockHistory v l)) := by
  apply run_independent
  intro i _
  exact ⟨(block_stats (hw.trace hn hm) l i).1,(block_stats (hv.trace hn hm) l i).1,
    same_block hw hv l i⟩

def contraction (w : Moves) (l ℓ : Nat) (bands : List Nat) : List History :=
  (parts (ℓ^2) bands).reverse.map (blockHistory w l)

/-- Every history following the prescribed batch counts can use a
single initial reserve, and all return the same size. -/
theorem pooled_group (hn : 4 ≤ n) (hm : M^2 ≤ n)
    (hw : Prescribed b₀ n M plan w) (roots : 0 < b₀) (level : l ≤ ℓ)
    (hℓ : 8 ≤ ℓ) (log : n ≤ 2^ℓ)
    {bands : List Nat} (group : bands ∈ groups n l (2^l*ℓ)) :
    let B := b₀*2^l*ℓ^3
    let V := 2^(29*b₀*2^l*ℓ^3)
    let xs := contraction w l ℓ bands
    Fits (n^50) B V xs ∧ 2^(B+12*B) ≤ run (n^50) V xs ∧
      ∀ v, Prescribed b₀ n M plan v →
        run (n^50) V xs = run (n^50) V (contraction v l ℓ bands) := by
  obtain ⟨fit,final⟩ := group_reserve_order (xs:=contraction w l ℓ bands) (hw.trace hn hm)
    roots level hℓ (by omega) log group ((List.reverse_perm _).map _)
  exact ⟨fit,final,fun _ hv => common_run hn hm hw hv _ _ _ _⟩

end ThinMatmul.PackedPool
