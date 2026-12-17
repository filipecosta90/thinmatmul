import ThinMatmul.PackedHistoryBinary
import ThinMatmul.PackedPoolBlock
import ThinMatmul.PackedRestrictionBranch

/-!
# A single ranked branch without the packed rank test

The held word is unrestricted. At each root the two readers use
their own rank and the actual binary slice matrices. Off-diagonal
reader words give the zero tensor, including when the held rank
differs from both. The agreement tests on held ranks can therefore
be performed independently on the reserved copies.
-/
namespace ThinMatmul.PackedBranch
open Lean.Grind ThinMatmul.Panel ThinMatmul.Interpolate ThinMatmul.BatchRestriction
open ThinMatmul.MultiTensor ThinMatmul.DisjointRecovery
open ThinMatmul.PackedDigit (cross cross_nodup)
open ThinMatmul.PackedHistory (Batch Active Rank triangular_iff)
universe u
variable {K : Type u} [CommRing K] {R : Type} [DecidableEq R] {w : Batch} {p a b c r s : Nat}

def source (K : Type u) [CommRing K] (s p a b r : Nat) : Tensor K where
  X := Digits s (a+1)
  Y := Word s (Cell p (b+r))
  Z := Word s (Cell p (b+r+a))
  xs := indices (Schedule.fin (a+1)) s
  ys := indices (cells p (b+r)) s
  zs := indices (cells p (b+r+a)) s
  coeff := base

abbrev Reader (s p : Nat) := Digits s (p+2) × (Fin s → Nat)

def readers (p : Nat) (v : Labels s) (f : Fin 4 → Nat) :=
  cross (dots (Nat.succ_pos (p+1)) s v) (axes s (f ∘ v))

def branch (K : Type u) [CommRing K] (p a b c : Nat) (v : Labels s) : Tensor K where
  X := Digits s (a+1)
  Y := Reader s p
  Z := Reader s p
  xs := indices (Schedule.fin (a+1)) s
  ys := readers p v (sourceLength a b c)
  zs := readers p v (targetLength a b c)
  coeff x y z := if y.1 = z.1 then convolutionBlocks v x y.2 z.2 else 0

theorem branch_distinct (p a b c : Nat) (v : Labels s) :
    (branch K p a b c v).Distinct :=
  ⟨indices_nodup _ (List.nodup_finRange _) _,
   cross_nodup (dots_nodup ..) (axes_nodup _),cross_nodup (dots_nodup ..) (axes_nodup _)⟩

variable (L : BinaryBatch.Laws K p a b c r) (A : Active R w)

def input (h : Rank w) (y : Reader w.s p) (u : Word w.s (Cell p (b+r))) :=
  prod (fun i => L.inputMap (A.labels h i) (y.1 i,y.2 i) (u i))

def output (g : Rank w) (z : Reader w.s p) (v : Word w.s (Cell p (b+r+a))) :=
  prod (fun i => L.outputMap (A.labels g i) (z.1 i,z.2 i) (v i))

theorem factor (t : Digits w.s (a+1)) (h g : Rank w) (y z : Reader w.s p)
    (hy : y ∈ readers p (A.labels h) (sourceLength a b c))
    (hz : z ∈ readers p (A.labels g) (targetLength a b c)) :
    total (indices (cells p (b+r)) w.s) (fun u =>
      total (indices (cells p (b+r+a)) w.s) (fun v =>
        base t u v * (input L A h y u * output L A g z v))) =
      A.slices L t (attach y.1 y.2) (attach z.1 z.2) h g := by
  let f := fun i j k => coefficient (t i) j k *
    (L.inputMap (A.labels h i) (y.1 i,y.2 i) j *
      L.outputMap (A.labels g i) (z.1 i,z.2 i) k)
  simp only [base,input,output,prod_mul]
  refine Eq.trans (double_factor _ _ f) ?_
  apply congrArg prod
  funext i
  exact L.factor _ _ _ _ _ ((axes_mem ..).mp (member hy).2 i)
    ((axes_mem ..).mp (member hz).2 i) (A.labels_binary h i) (A.labels_binary g i)

theorem evaluation (t : Digits w.s (a+1)) (h g : Rank w) (y z : Reader w.s p)
    (hy : y ∈ readers p (A.labels h) (sourceLength a b c))
    (hz : z ∈ readers p (A.labels g) (targetLength a b c)) :
    (source K w.s p a b r).form (delta (I:=Digits w.s (a+1)) t) (input L A h y) (output L A g z) =
      if h = g then (branch K p a b c (A.labels h)).coeff t y z else 0 := by
  let F := fun j => total (indices (cells p (b+r)) w.s) (fun u =>
    total (indices (cells p (b+r+a)) w.s) (fun v =>
      base j u v * (input L A h y u * output L A g z v)))
  refine Eq.trans (b := F t) ?_ ?_
  · refine Eq.trans ?_ (MultiTensor.pick _ (indices_nodup (Schedule.fin (a+1)) (List.nodup_finRange _) _)
      t (indices_cover ..) F)
    simp only [Tensor.form,source]
    apply congr_sum
    intro i _
    unfold F
    rw [← pull]
    apply congr_sum
    intro j _
    rw [← pull]
    apply congr_sum
    intro k _
    change base i j k * (delta t i * input L A h y j * output L A g z k) = _
    grind
  · unfold F
    rw [factor L A t h g y z hy hz,A.binary_block L t _ _ h g
      (fun i => (axes_mem ..).mp (member hy).2 i) (fun i => (axes_mem ..).mp (member hz).2 i)]
    simp only [triangular_iff]
    split
    · rename_i e
      subst g
      exact return_dot _ _ _ _ (member hy).1 (member hz).1 t y.2 z.2
    · rfl

def split (h : Rank w) : Restriction (source K w.s p a b r) (branch K p a b c (A.labels h)) :=
  ⟨⟨delta (I:=Digits w.s (a+1)),input L A h,output L A h⟩,fun t _ y hy z hz =>
    (evaluation L A t h h y z hy hz).trans (ite_eq_left rfl)⟩

theorem split_zero (i j k : Rank w) (ne : j ≠ k) :
    ∀ x ∈ (branch K p a b c (A.labels i)).xs, ∀ y ∈ (branch K p a b c (A.labels j)).ys,
      ∀ z ∈ (branch K p a b c (A.labels k)).zs,
      (source K w.s p a b r).form ((split L A i).maps.left x)
        ((split L A j).maps.right y) ((split L A k).maps.out z) = 0 :=
  fun t _ y hy z hz => (evaluation L A t j k y z hy hz).trans (ite_eq_right ne)

def forks : PackedRestriction.Siblings (source K w.s p a b r)
    (fun h => branch K p a b c (A.labels h)) :=
  ⟨split L A,split_zero L A⟩

def monomial (K : Type u) [CommRing K] (size : (p+1)*r = b+c+a) (A : Active R w) :
    PackedRestriction.Siblings (source K w.s p a b r)
      (fun h => branch K p a b c (A.labels h)) :=
  forks (BinarySplit.laws K size) A

end ThinMatmul.PackedBranch
