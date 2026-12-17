import ThinMatmul.BlockVarianceIntervals

/-!
# Uniform padding, frozen coordinates and outside slots

Any fiber with the same number of entries over every tuple preserves
the grade distribution. This includes unused positions and all spare
digits, even though their intermediate contents may be zero. The
actual names and orders of the slots may vary from step to step.
-/
namespace ThinMatmul.BlockVariance
open Lean.Grind Std GradedMoments
attribute [local instance] Semiring.natCast
universe v
variable {A : Type v} [Field A] [LE A] [LT A] [LawfulOrderLT A] [IsLinearOrder A]
  [OrderedRing A] {S I : Type} {c n τ d : Nat}

def neutral (A : Type v) [Field A] [LE A] [LT A] [LawfulOrderLT A] [IsLinearOrder A]
    [OrderedRing A] (c : Nat) : Digit A where
  bit := ⟨0,Std.le_refl _,by grind⟩
  letters := List.replicate c false
  balance := by simp [List.countP_replicate,Semiring.mul_zero,Semiring.natCast_zero]

theorem unchanged (l : List (Digit A)) (c : Nat) :
    variance ((l ++ [neutral A c]).map Digit.bit) = variance (l.map Digit.bit) := by
  simp only [variance,List.map_append,append_sum,List.map_cons,List.map_nil,
    List.sum_cons,List.sum_nil,neutral,Bit.var,Semiring.zero_mul,Semiring.add_zero]

theorem outcomes_pad (l : List (Digit A)) (c : Nat) :
    outcomes (l ++ [neutral A c]) =
      (outcomes l).flatMap (fun x => List.replicate c x) := by
  induction l with
  | nil =>
    simp [outcomes,neutral,values,AddCommGroup.neg_zero]
    induction c with
    | zero => rfl
    | succ c ih =>
      rw [List.replicate_succ,List.flatMap_cons,ih,List.replicate_succ]
      simp [Semiring.add_zero]
  | cons b l ih =>
    simp only [List.cons_append,outcomes,ih,List.flatMap_assoc,List.map_flatMap,
      List.flatMap_map,List.map_replicate]

/-- A step can identify a fiber using any coordinates, including
different names for inactive branches or different reserved copies. -/
theorem padded_law (g : S → A) (rows : List S) (l : List (Digit A))
    (law : rows.map g = outcomes l)
    (f : S → List I) (z : I → A)
    (size : ∀ s ∈ rows, (f s).length = c)
    (preserve : ∀ s ∈ rows, ∀ i ∈ f s, z i = g s) :
    (rows.flatMap f).map z = outcomes (l ++ [neutral A c]) := by
  rw [outcomes_pad,← law,List.flatMap_map,List.map_flatMap]
  rw [List.flatMap_def,List.flatMap_def]
  apply congrArg List.flatten
  apply List.map_congr_left
  intro s hs
  rw [List.map_congr_left (g:=fun _ => g s) (preserve s hs),List.map_const',size s hs]

def scale (A : Type v) [Field A] (n τ : Nat) : A := 1 / ((n:A)*(τ:A))
def gap (A : Type v) [Field A] (n d : Nat) : A := (d:A) / ((n:A)*(n:A))

theorem normalize (hn : 0 < n) (hτ : 0 < τ) :
    scale A n τ * (n:A) * (τ:A) = 1 := by
  have h := OrderedRing.mul_pos (ReaderSwap.cast_pos (A:=A) hn) (ReaderSwap.cast_pos hτ)
  rw [scale,Semiring.mul_assoc,Field.div_mul_cancel (by grind)]

theorem normalize_gap (hn : 0 < n) (d : Nat) :
    gap A n d * (n:A) * (n:A) = (d:A) := by
  have h := OrderedRing.mul_pos (ReaderSwap.cast_pos (A:=A) hn) (ReaderSwap.cast_pos hn)
  rw [gap,Semiring.mul_assoc,Field.div_mul_cancel (by grind)]

theorem padded (hn : 0 < n) (hτ : 0 < τ)
    (g : S → A) (rows : List S) (l : List (Digit A))
    (law : rows.map g = outcomes l)
    (var : variance (l.map Digit.bit) ≤ (d:A)*(τ:A)^2)
    (f : S → List I) (z : I → A)
    (size : ∀ s ∈ rows, (f s).length = c)
    (preserve : ∀ s ∈ rows, ∀ i ∈ f s, z i = g s)
    (idle : List I) (zero : ∀ i ∈ idle, z i = 0)
    {slots : List I} (order : (rows.flatMap f ++ idle).Perm slots) :
    Distributed (fun i => scale A n τ * z i) (gap A n d) slots := by
  refine Distributed.perm (Distributed.append ?_ (.zero idle ?_)) order
  · apply from_grades (digits:=l ++ [neutral A c]) hn hτ (normalize hn hτ) (normalize_gap hn d)
    · rw [unchanged]; exact var
    · rw [← padded_law g rows l law f z size preserve,List.map_map]
      exact List.Perm.refl _
  · intro i hi
    rw [zero i hi,Semiring.mul_zero]

/-- Uniform coordinates with an arbitrary Cartesian list of passive slots. -/
def rows (l : List S) (p : List I) := l.flatMap fun s => p.map fun i => (s,i)

theorem length (l : List S) (p : List I) :
    (rows l p).length = l.length*p.length := by
  simp [rows,List.length_flatMap,List.map_const',List.sum_replicate_nat]

theorem passive (hn : 0 < n) (hτ : 0 < τ)
    (g : S → A) (l : List S) (ds : List (Digit A))
    (law : l.map g = outcomes ds)
    (var : variance (ds.map Digit.bit) ≤ (d:A)*(τ:A)^2)
    (p : List I) :
    Distributed (fun i : S × I => scale A n τ * g i.1) (gap A n d) (rows l p) := by
  apply padded (c:=p.length) hn hτ g l ds law var
    (fun s => p.map fun i => (s,i)) (fun i => g i.1) (by simp) _ [] (by simp) (by simp [rows])
  intro s _ i hi
  obtain ⟨j,_,rfl⟩ := List.mem_map.mp hi
  rfl

end ThinMatmul.BlockVariance
