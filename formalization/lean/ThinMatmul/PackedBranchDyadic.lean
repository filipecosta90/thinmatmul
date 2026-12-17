import ThinMatmul.PackedBranch
import ThinMatmul.PackedBranchCounts

/-!
# Supplying the per-block room from the dyadic group bound

All three physical dots can start with the same K′ = 29 reserve.
The local layouts need to match only the aggregate active counts
of a prescribed dyadic history on each pair.
-/
namespace ThinMatmul.PackedBranch
open ThinMatmul.PackedPool (Moves Prescribed Same Valid blockHistory)
open ThinMatmul.BlockVariance (parts groups)
variable {n M b₀ l ℓ s H B : Nat} {w : Fin 3 → Moves}
  {F G : Shapes s} {V : Dots} {bs : List (List Job)} {xs : List Pools}

inductive Layouts (s : Nat) : List (List Job) → List Pools → Shapes s → Shapes s → Type
  | done {F : Shapes s} : Layouts s [] [] F F
  | step {j : List Job} {bs : List (List Job)} {x : Pools} {xs : List Pools}
      {F G J : Shapes s} (P : Plan s j F G) (counts : ∀ i, Same (events j i) (x i))
      (tail : Layouts s bs xs G J) : Layouts s (j::bs) (x::xs) F J

def enough (H B : Nat) (V : Dots) (xs : List Pools) :=
  ∀ i, PackedPool.Fits H B (V i) (xs.map (fun x => x i))

def valid (xs : List Pools) := ∀ x ∈ xs, ∀ i, Valid (x i)

namespace Layouts

noncomputable def group (gap : H < 2^B) :
    {bs : List (List Job)} → {xs : List Pools} → {F G : Shapes s} → {V : Dots} →
    Layouts s bs xs F G → valid xs → enough H B V xs → Group s H bs V F G
  | _,_,_,_,_,.done,_,_ => .done
  | _,_,_,_,V,@Layouts.step _ j _ x _ _ _ _ P counts tail,ok,fit => by
      have room : Pooled j H V x := by
        refine ⟨ok x List.mem_cons_self,counts,?_⟩
        intro i
        have pos := (PackedPool.positive (ok _ List.mem_cons_self i)).1
        exact Nat.lt_of_lt_of_le (Nat.mul_lt_mul_of_pos_right gap pos) (fit i).1
      refine .step P x room (group gap tail
        (fun y h => ok y (List.mem_cons_of_mem _ h)) ?_)
      intro i
      rw [room.common i]
      exact (fit i).2.2

end Layouts

def pools (w : Fin 3 → Moves) (l ℓ : Nat) (bands : List Nat) : List Pools :=
  (parts (ℓ^2) bands).reverse.map (fun b i => blockHistory (w i) l b)

def loan (b₀ l ℓ : Nat) : Dots := fun _ => 2^(29*b₀*2^l*ℓ^3)

noncomputable def reserved {plan : Fin 3 → PackedPool.Plan}
    (hn : 4 ≤ n) (hm : M^2 ≤ n) (hw : ∀ i, Prescribed b₀ n M (plan i) (w i))
    (roots : 0 < b₀) (level : l ≤ ℓ) (hℓ : 8 ≤ ℓ) (log : n ≤ 2^ℓ)
    {bands : List Nat} (g : bands ∈ groups n l (2^l*ℓ))
    (a : Layouts s bs (pools w l ℓ bands) F G) :
    Group s (n^50) bs (loan b₀ l ℓ) F G := by
  have gap : n^50 < 2^(b₀*2^l*ℓ^3) := by
    apply Nat.lt_of_le_of_lt (Nat.pow_le_pow_left log _)
    rw [← Nat.pow_mul,Nat.mul_comm ℓ 50]
    apply Nat.pow_lt_pow_right (by decide : 1 < 2)
    apply Nat.lt_of_lt_of_le _ (Nat.le_mul_of_pos_left _ (Nat.mul_pos roots (Nat.two_pow_pos l)))
    have := Nat.pow_le_pow_left hℓ 2
    rw [Nat.pow_succ]
    exact Nat.mul_lt_mul_of_pos_right (by omega) (by omega)
  apply a.group gap
  · intro x hx i
    obtain ⟨b,_,rfl⟩ := List.mem_map.mp hx
    exact (PackedPool.block_stats ((hw i).trace hn hm) l b).1
  · intro i
    rw [pools,List.map_map]
    exact (PackedPool.pooled_group hn hm (hw i) roots level hℓ log g).1

end ThinMatmul.PackedBranch
