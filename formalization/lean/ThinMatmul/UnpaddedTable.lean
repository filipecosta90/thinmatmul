import ThinMatmul.UnpaddedPrefix

/-!
# Building the same short list with scans over original inputs

The padded alphabet affects the one-factor cost and moment estimate.
The powered alphabet in the work bound consists of the original inputs.
-/
namespace ThinMatmul.WindowPower.Unpadded
open Lean.Grind Std Layer WeightedScan GradedMoments
attribute [local instance] Semiring.natCast
universe u v
variable {S J : Type} [DecidableEq J] [DecidableEq S] {K : Type u} [CommRing K]
    {P B t : Nat} {A : Type v} [Field A] [LE A] [DecidableLE A] [LT A]
    [LawfulOrderLT A] [IsLinearOrder A] [OrderedRing A] {γ R : A}
    (a : Layout J S) (fs : List (Step K S P)) (bs : List (Band S A)) (n : Nat)
    (c : Code K γ R t) (X : Fin B → List J → K)

def atTime (b : Band S A) (j : Nat) : Table S K B :=
  let y := Cutoff.evaluate (b.z n) γ (prefixNet a (fs.take j)) c X
  (Cutoff.stored (b.z n) γ a.slots.entries t).map fun w => ((j,w),fun i => y i w)

def fill : Table S K B :=
  bs.flatMap fun b => b.times.flatMap (atTime a fs n c X b)

theorem same_table (hr : 0 < R) (cap : Bounded bs n γ R) :
    fill a fs bs n c X =
      Table.fill fs bs a.slots a.distinct n c (fun i => padded a t (X i)) := by
  simp only [fill,Table.fill,List.flatMap_def]
  apply congrArg List.flatten
  apply List.map_congr_left
  intro b hb
  apply congrArg List.flatten
  apply List.map_congr_left
  intro j _
  apply List.map_congr_left
  intro w hw
  have hit := (Cutoff.stored_iff _ _ _ _).mp hw
  have len := ((WeightedRows.mem_words _ _ _).mp hit.1).1
  let z := packTuple t w len
  have ez : entries t z = w := pack_entries _ _ len
  apply congrArg (Prod.mk (j,w))
  funext i
  have left := tensor_prefix a (fs.take j) t (X i) z
  have right := prefix_scan a.slots a.distinct (fs.take j) t (padded a t (X i)) z
  rw [ez,ScanCircuit.tensor_expansion,len] at left right
  exact (Cutoff.evaluate_correct (b.z n) γ (prefixNet a (fs.take j)) c hr
    (cap b hb) X i w len hit.2).trans (left.trans (right.symm.trans
      (Cutoff.evaluate_correct (b.z n) γ (Sparse.network a.slots a.distinct (fs.take j)) c
        hr (cap b hb) (fun l => byWord t (padded a t (X l))) i w len hit.2).symm))

def charge (B : Nat) (b : Band S A) (j : Nat) :=
  Cutoff.cost (b.z n) γ (prefixNet a (fs.take j)) c B

def cost (B : Nat) :=
  (bs.map fun b => (b.times.map (charge a fs n c B b)).sum).sum

def overhead (P depth D : Nat) := 1 + D*(3*(P+1)*depth)

omit [DecidableEq J] [CommRing K] in
theorem base {D : Nat} (pad : a.slots.size ≤ a.orig.size*D) (j : Nat) :
    (prefixNet a (fs.take j)).cost ≤ a.orig.size * overhead P fs.length D := by
  rw [overhead,Nat.mul_add,Nat.mul_one,← Nat.mul_assoc]
  apply Nat.add_le_add_left
  apply Nat.le_trans (Sparse.code_cost _ _ _)
  exact Nat.mul_le_mul pad (Nat.mul_le_mul_left _ (by rw [List.length_take]; omega))

omit [DecidableEq J] in
theorem cost_bound {D : Nat} (pad : a.slots.size ≤ a.orig.size*D)
    (E : Exponential A) (pos : 0 < γ) (hγ : γ ≤ R) (ht : 0 < t)
    (few : 1 < t → (a.slots.size:A) * E.e (-γ) * 2 ≤ (a.orig.size:A))
    (many : t ≤ B) (moment : Moments bs a.slots γ n E) :
    (cost a fs bs n c B:A)*γ ≤
      ((visits bs * (2*100*16*2305*B*a.orig.size^t*overhead P fs.length D):Nat):A)*R := by
  induction bs with
  | nil => simp [cost,visits,Semiring.zero_mul,Semiring.natCast_zero,Std.le_refl]
  | cons b bs ih =>
    have head := Table.sum_cost (charge a fs n c B b) b.times
      (2*100*16*2305*B*a.orig.size^t*overhead P fs.length D) fun j _ =>
        Cutoff.cost_bound (b.z n) γ E (prefixNet a (fs.take j)) c pos hγ ht
          (moment b List.mem_cons_self) few (by unfold overhead; omega) (base a fs pad j) many
    rw [Band.times_length] at head
    have tail := ih (fun r hr => moment r (List.mem_cons_of_mem _ hr))
    unfold cost visits at *
    rw [List.map_cons,List.sum_cons,List.map_cons,List.sum_cons,Nat.add_mul,
      Semiring.natCast_add,Semiring.natCast_add,Semiring.right_distrib,Semiring.right_distrib]
    exact OrderedAdd.add_le_add head tail

end ThinMatmul.WindowPower.Unpadded
