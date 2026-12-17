import ThinMatmul.BlockVarianceBudget
import ThinMatmul.WindowShearLaw

/-!
# Local matrices controlled by the entire tuple of digits

Once the split digits are fixed, every root has a list of local
parts. Both the partition and the matrices may depend on *all*
split digits. For the block law only the number of roots and the
total number of coordinates before padding must be the same.
-/
namespace ThinMatmul.BlockVariance.Window
open Lean.Grind Std GradedMoments
open ThinMatmul.WindowShear (Root slots Cells volume shear_rows shear_bits slots_size)
attribute [local instance] Semiring.natCast
universe u v
variable {A : Type v} [Field A] [LE A] [LT A] [LawfulOrderLT A] [IsLinearOrder A]
  [OrderedRing A] {K : Type u} [CommRing K] {P h d n k σ D R B : Nat}
  {moves : List Move}

abbrev Matrices (K : Type u) [CommRing K] (P : Nat) (moves : List Move) :=
  Tuple moves → List (Root K P)

variable (M : Matrices K P moves)

abbrev Part (h D : Nat) (x : Tuple moves) :=
  Cells (h+1) (M x) × SpareCopies.addresses h (D-(M x).length)
abbrev Slot (h D : Nat) := (x : Tuple moves) × Part M h D x

def fiber (h D : Nat) (x : Tuple moves) : List (Slot M h D) :=
  (((slots (h+1) (M x)).pair (reserves h (D-(M x).length))).entries.map
    (fun y => ⟨x,y⟩))

def all (h D : Nat) : Schedule (Slot M h D) where
  entries := (tuples moves).entries.flatMap (fiber M h D)
  covers z := by
    obtain ⟨x,y⟩ := z
    exact List.mem_flatMap.mpr ⟨x,(tuples moves).covers x,List.mem_map.mpr
      ⟨y,((slots (h+1) (M x)).pair (reserves h _)).covers _,rfl⟩⟩

theorem fiber_size (h D : Nat) (x : Tuple moves) :
    (fiber M h D x).length = (h+1)^(M x).length * volume (M x) * h^(D-(M x).length) := by
  rw [fiber,List.length_map,← Schedule.size,Schedule.size_pair,slots_size,reserves_size]

/-- A control policy selects matrices and residue partitions. Preserving
the count of local coordinates suffices even for an identity part. -/
structure Shape (R B : Nat) : Prop where
  roots : ∀ x, (M x).length = R
  size : ∀ x, volume (M x) = B

theorem size (h D : Nat) (same : Shape M R B) :
    (all M h D).size = (tuples moves).size * ((h+1)^R*B*h^(D-R)) := by
  simp [Schedule.size,all,List.length_flatMap,fiber_size,same.roots,same.size,
    List.map_const',List.sum_replicate_nat]

theorem block_law (h D : Nat) (same : Shape M R B)
    (A : Type v) [Field A] [LE A] [LT A] [LawfulOrderLT A] [IsLinearOrder A] [OrderedRing A] :
    (all M h D).entries.map (fun i => center A moves i.1) =
      outcomes (digits A moves ++ [neutral A ((h+1)^R*B*h^(D-R))]) := by
  apply padded_law _ _ _ (uniform A _) (fiber M h D)
  · intro x hx
    rw [fiber_size,same.roots,same.size]
  · intro x _ i hi
    obtain ⟨y,_,rfl⟩ := List.mem_map.mp hi
    rfl

variable (bias : Layer.Bias A) (h p : Nat) (r : K) (dir : Bool)

def grade (D : Nat) (z : Slot M h D) : A := (WindowShear.shear bias h p r dir (M z.1)).grade z.2.1

theorem shear_distribution (hn : 0 < n) (D : Nat) (small : ∀ x, (M x).length ≤ 2*d) :
    Distributed (fun z => scale A n 2 * grade M bias h p r dir D z)
      (gap A n d) (all M h D).entries := by
  have one (x : Tuple moves) :
      Distributed (fun z => scale A n 2 * grade M bias h p r dir D z)
        (gap A n d) (fiber M h D x) := by
    have var : variance ((WindowShear.shear bias h p r dir (M x)).digits.map Digit.bit) ≤ (d:A)*((2:Nat):A)^2 := by
      apply Std.le_trans (variance_range _).2
      rw [List.length_map,WindowShear.shear_bits,← Semiring.natCast_pow,← Semiring.natCast_mul]
      exact OrderedRing.natCast_le_natCast_of_le _ _
        (Nat.le_trans (small x) (by simp; omega))
    have law := passive hn (by decide : 0 < 2) _ _ _ (WindowShear.shear bias h p r dir (M x)).law
      var (reserves h (D-(M x).length)).entries
    rw [shear_rows] at law
    exact reindex law (fun y => (⟨x,y⟩ : Slot M h D))
      (fun z => scale A n 2 * grade M bias h p r dir D z) (fun _ => rfl)
  change Distributed _ _ ((tuples moves).entries.flatMap _)
  induction (tuples moves).entries with
  | nil => exact .zero [] (by simp)
  | cons x xs ih => exact .append (one x) ih

/-- Every stage keeps the same block score distribution over its
split tuples. The shears have a separate, simultaneous score. -/
theorem simultaneous {l : Nat} {bands : List Nat}
    (M : Matrices K P (blockMoves d l bands))
    (hn : 0 < n) (hk : 0 < k) (short : bands.length ≤ k^2)
    (same : Shape M R B) (few : R ≤ 2*d) (h D : Nat)
    (bias : Layer.Bias A) (p : Nat) (r : K) (dir : Bool) :
    Distributed (fun i : Slot M h D => scale A n (2*k) * center A _ i.1)
      (gap A n d) (all M h D).entries ∧
    Distributed (fun z => scale A n 2 * grade M bias h p r dir D z)
      (gap A n d) (all M h D).entries := by
  refine ⟨?_,shear_distribution M bias h p r dir hn D (fun x => (same.roots x).symm ▸ few)⟩
  have var := block_bound (A:=A) d l bands short
  apply from_grades (digits:=digits A (blockMoves d l bands) ++ [neutral A ((h+1)^R*B*h^(D-R))])
    hn (by omega : 0 < 2*k) (normalize hn (by omega)) (normalize_gap hn d)
  · rw [unchanged]
    exact var
  · rw [← block_law M h D same A,List.map_map]
    exact List.Perm.refl _

end ThinMatmul.BlockVariance.Window
