import ThinMatmul.SingleRunLengths
import ThinMatmul.SingleRunReserve

/-!
# The packed restriction for a single dyadic group of one run

The dots here are precisely the local loans. The unused portion of
each dot of the surrounding problem is outside this group.
-/
namespace ThinMatmul.SingleRun
open Lean.Grind MultiTensor
open Population (ell r mesh_size ell_pos)
open ThinMatmul.Dyadic (level)
open PackedHistory (Batch)
open PackedRestriction (Dimensions Points)
open PackedBranch (Job Shapes Layouts pools batches config times finalDots volume)
universe u
variable {K : Type u} [Field K] {s n d M : Nat} {bs : List (List Job)}
  {F G : Shapes s} {P : Dimensions}

def count (n : Nat) (bs : List (List Job)) := columns (radix n) (batches bs)

def copies (n I : Nat) (bs : List (List Job)) :=
  ((batches bs).map Batch.M).prod *
    (I / PackedReserve.cost n (radix n) (count n bs) (batches bs) (right n (batches bs)))

noncomputable def returned (s n : Nat) (bs : List (List Job)) :=
  times (finalDots (n^50) bs (PackedBranch.loan s (level n) (ell n)))
    (volume (count n bs) (right n (batches bs)))

noncomputable def restriction (I : Nat) {f : Fin 3 → PackedPool.Plan}
    (hn : 257 ≤ n) (hd : n*r n*ell n ≤ d) (hu : d ≤ n^5)
    (run : s ∈ sizes n d) (hm : M^2 ≤ n)
    (a : ∀ i, Schedule s n M (f i)) {bands : List Nat}
    (g : bands ∈ BlockVariance.groups n (level n) (r n*ell n))
    (layout : Layouts s bs (pools (fun i => (a i).moves) (level n) (ell n) bands) F G)
    (q : Points K P) (distinct : ∀ a i, i < count n bs → Function.Injective (q a i))
    (room : PackedReserve.Within (count n bs) (out n (batches bs)) P)
    (ceiling : ∀ a i, i < count n bs →
      P a i * n^20 ≤ (n^20+1) * out n (batches bs) a i) :
    Restriction ((config I (PackedBranch.loan s (level n) (ell n)) F).tensor K)
      ((config (copies n I bs) (returned s n bs) G).tensor K) := by
  have bound : n ≤ d := Nat.le_trans (Nat.le_mul_of_pos_right _ (mesh_size hn).1)
    (Nat.le_trans (Nat.le_mul_of_pos_right _ (ell_pos _)) hd)
  let group := reserve hn bound run hm a g layout
  exact PackedReserve.group group I (Nat.pow_pos (by omega)) (by omega)
    (radix_size n).1 (columns_spec.mpr (Nat.le_refl _))
    (small_batch (by omega) bound hu run group.policy)
    (right n (batches bs)) q distinct room ceiling

end ThinMatmul.SingleRun
