import IntegerKernelColumns
import RouteRaw
set_option autoImplicit false
set_option maxHeartbeats 1000000
set_option maxRecDepth 4200
namespace ThinMatmul.IntegralAlgebra.Modular
open ReaderSwap PolynomialSplit BinarySplit
open PackedBranch.Parallel hiding Bound
section
variable {m u t n v w a b c r d : ℕ} {s : Bool} {hm : 0 < m}

def limit (s : Bool) (n : ℕ) := 2 + ((n+1)*1+(n+1)*1) + 2*p s n +
  (p s n*expense s n 3 + p s n*expense s n 3)

def Lifts (d : ℕ) (L : Lift (K hm) u t r b c) :=
  ∀ (x : Address u t) i j k, Raw d (L.put (onePoly x) i j k)

def Reads (d : ℕ) (D : Decoder (K hm) u t r b) :=
  ∀ {l : ℕ} (x : Cell u t l) i j k, Raw d (D.get (PackedBranch.Parallel.unit x) i j k)

def rawUnit {l : ℕ} (x : Cell u t l) (i j k) :
    Raw 1 (PackedBranch.Parallel.unit (K:=K hm) x i j k) := by
  unfold PackedBranch.Parallel.unit
  split
  · exact Raw.one
  exact Raw.zero _

def rawPoly (x : Address u t) (i k) :
    Raw 1 (onePoly (K:=K hm) x i k) := by
  unfold onePoly
  split
  · exact Raw.one
  exact Raw.zero _

def plainIn (ht : 0 < t) (size : t*r=b+c) (hd : 1 ≤ d) :
    Lifts d (plainAt (K hm) u ht size) := by
  cases t with
  | zero => omega
  | succ t =>
    intro x i j k
    apply Raw.weaken _ hd
    apply Raw.merged
    intro a
    unfold PolynomialSplit.pack
    split
    · exact Raw.zero _
    split
    · exact rawPoly .. 
    exact Raw.zero _

def plainRead (ht : 0 < t) (size : b ≤ t*r) (hd : 2*t ≤ d) :
    Reads d (plainOut (K hm) u ht size).val := by
  cases t with
  | zero => omega
  | succ t =>
    intro l x i j k
    refine Raw.weaken (Raw.back (rawUnit x i)
      (fun k => (Raw.combined (rawUnit x i) r ((t+1)*r+k)).neg) r j k) (by omega)

def directional (hn : 0 < n) (hr : 0 < r) :
    Lifts (limit s n) (directionLift (K hm) s hn hr) := by
  intro x i j k
  change Raw _ (ReaderSwap.row (directions (coeff
    (request s (onePoly (K:=K hm) x) (ReaderResidue.label hr k)))) i j (k/r))
  unfold ReaderSwap.row
  split
  · refine Raw.weaken (dirs (coeffH (a:=1) ?_) _ _) (by unfold limit; omega)
    exact fun _ => rawPoly _ _ _
  exact Raw.zero _

def decodeBound (hn : 0 < n) (hr : 0 < r) :
    Reads (limit s n) (directionDecoder (K hm) s hn hr) := by
  intro l x i j k
  change Raw _ (ReaderSwap.decode
    (project hn (gather s (ReaderResidue.label hr k) (PackedBranch.Parallel.unit (K:=K hm) x))) i j (k/r))
  refine Raw.weaken (undoH (a:=3) ?_ _ _ _) (by unfold limit; omega)
  intro z v
  exact (rawUnit x _ _ _).sub (dirs (a:=1) (fun _ => rawUnit x _ _ _) _ _)

end
end ThinMatmul.IntegralAlgebra.Modular
