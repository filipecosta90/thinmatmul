import RouteColumns
namespace ThinMatmul.IntegralAlgebra.VectorBranch.Routed
open ReaderSwap PolynomialSplit BinarySplit
open PackedBranch.Parallel hiding Bound
noncomputable section
variable {m u t n v w a b c r d : ℕ} {s : Bool} {hm : 0 < m}

def limit (s : Bool) (n : ℕ) := 2 + ((n+1)*1+(n+1)*1) + 2*p s n +
  (p s n*repair s n 3 + p s n*repair s n 3)

def Lifts (d : ℕ) (L : Lift (K hm) u t r b c) :=
  ∀ (x : Address u t) i j k, Bound d (L.put (onePoly x) i j k)

def Reads (d : ℕ) (D : Decoder (K hm) u t r b) :=
  ∀ {l : ℕ} (x : Cell u t l) i j k, Bound d (D.get (PackedBranch.Parallel.unit x) i j k)

theorem rawUnit {l : ℕ} (x : Cell u t l) (i j k) :
    Bound 1 (PackedBranch.Parallel.unit (K:=K hm) x i j k) := by
  unfold PackedBranch.Parallel.unit
  split
  · exact Bound.one
  exact Bound.zero _

theorem rawPoly (x : Address u t) (i k) :
    Bound 1 (onePoly (K:=K hm) x i k) := by
  unfold onePoly
  split
  · exact Bound.one
  exact Bound.zero _

theorem plainIn (ht : 0 < t) (size : t*r=b+c) (hd : 1 ≤ d) :
    Lifts d (plainAt (K hm) u ht size) := by
  cases t with
  | zero => omega
  | succ t =>
    intro x i j k
    apply Bound.weaken _ hd
    apply Bound.merged
    intro a
    unfold PolynomialSplit.pack
    split
    · exact Bound.zero _
    split
    · exact rawPoly .. 
    exact Bound.zero _

theorem plainRead (ht : 0 < t) (size : b ≤ t*r) (hd : 2*t ≤ d) :
    Reads d (plainOut (K hm) u ht size).val := by
  cases t with
  | zero => omega
  | succ t =>
    intro l x i j k
    refine Bound.weaken (Bound.back (rawUnit x i)
      (fun k => (Bound.combined (rawUnit x i) r ((t+1)*r+k)).neg) r j k) (by omega)

theorem directional (hn : 0 < n) (hr : 0 < r) :
    Lifts (limit s n) (directionLift (K hm) s hn hr) := by
  intro x i j k
  change Bound _ (ReaderSwap.row (directions (coeff
    (request s (onePoly (K:=K hm) x) (ReaderResidue.label hr k)))) i j (k/r))
  unfold ReaderSwap.row
  split
  · refine Bound.weaken (dirs (coeffH (a:=1) ?_) _ _) (by unfold limit; omega)
    exact fun _ => rawPoly _ _ _
  exact Bound.zero _

theorem decodeBound (hn : 0 < n) (hr : 0 < r) :
    Reads (limit s n) (directionDecoder (K hm) s hn hr) := by
  intro l x i j k
  change Bound _ (ReaderSwap.decode
    (project hn (gather s (ReaderResidue.label hr k) (PackedBranch.Parallel.unit (K:=K hm) x))) i j (k/r))
  refine Bound.weaken (undoH (a:=3) ?_ _ _ _) (by unfold limit; omega)
  intro z v
  exact (rawUnit x _ _ _).sub (dirs (a:=1) (fun _ => rawUnit x _ _ _) _ _)

end
end ThinMatmul.IntegralAlgebra.VectorBranch.Routed
