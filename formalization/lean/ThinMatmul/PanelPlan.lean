import ThinMatmul.PanelTiles

/-!
# Multiplication plans and the overhead of the two padded edges

The plan fixes all combinatorial data before the coefficient groups
or the product map are chosen.
-/

namespace ThinMatmul.Panel
open ThinMatmul.Universal Lean.Grind
universe u v w
variable {U : Type u} {V : Type v} {W : Type w} [IntModule U] [IntModule V] [IntModule W]
  {K : Type u} {a b n Q s : Nat}

inductive Plan (a b n : Nat) where
  | direct
  | tiled {Q s : Nat} (B : Batch Q s n)

namespace Plan
variable (P : Plan a b n)

def products : Nat :=
  match P with
  | .direct => a*b*n
  | .tiled (Q := Q) (s := s) B => (Batch.tileList a b Q s).length * B.cost

def run (μ : Biadditive U V W) (X : Fin a → Fin b → U) (Y : Fin b → Fin n → V) :
    Fin a → Fin n → W :=
  match P with
  | .direct => fun i k => total (List.finRange b) (fun j => μ.apply (X i j) (Y j k))
  | .tiled B => B.tiled μ X Y

theorem run_correct (μ : Biadditive U V W)
    (X : Fin a → Fin b → U) (Y : Fin b → Fin n → V) (i : Fin a) (k : Fin n) :
    P.run μ X Y i k = total (List.finRange b) (fun j => μ.apply (X i j) (Y j k)) := by
  cases P with
  | direct => rfl
  | tiled B => exact B.tiled_correct μ X Y i k

def ringProduct [CommRing K] : Biadditive K K K :=
  ⟨(· * ·), by intros; grind, by intros; grind⟩

def eval [CommRing K] (X : Fin a → Fin b → K) (Y : Fin b → Fin n → K) (i : Fin a) (k : Fin n) :=
  P.run ringProduct X Y i k

def Correct (P : Plan a b n) (K : Type u) [CommRing K] :=
  ∀ (X : Fin a → Fin b → K) (Y : Fin b → Fin n → K) i k,
    P.eval X Y i k = ScanCircuit.sumOn (List.finRange b) (fun j => X i j * Y j k)

theorem correct (K : Type u) [CommRing K] : P.Correct K := by
  intro X Y i k
  exact P.run_correct ringProduct X Y i k

end Plan

theorem overhead (pos : 0 < n) :
    (n+1)*(n+1)*(n+3) ≤ n*n*(n+15) := by
  have h : n ≤ n*n := by simpa using Nat.mul_le_mul_left n pos
  simp only [Nat.mul_add, Nat.add_mul, Nat.one_mul, Nat.mul_one]
  omega

theorem reduce_fraction {x y r : Nat} (pos : 0 < n) (small : n ≤ r)
    (h : x * r ≤ y * (r+3)) : x * n ≤ y * (n+3) := by
  apply Nat.le_of_mul_le_mul_right _ (Nat.lt_of_lt_of_le pos small)
  calc
    x*n*r = x*r*n := by ac_rfl
    _ ≤ y*(r+3)*n := Nat.mul_le_mul_right _ h
    _ ≤ y*(n+3)*r := by
      rw [Nat.mul_assoc,Nat.mul_assoc,Nat.add_mul,Nat.add_mul,Nat.mul_comm r n]
      exact Nat.mul_le_mul_left y (Nat.add_le_add_left (Nat.mul_le_mul_left 3 small) _)

theorem tiled_bound (B : Batch Q s n) (ha : Q*s*n ≤ a) (hb : s*n ≤ b)
    (h : B.cost * n ≤ Q*s*s*(n+3)) :
    (Plan.tiled B : Plan a b n).products * n ≤ a*b*(n+15) := by
  apply Nat.le_of_mul_le_mul_right _ (Nat.mul_pos B.pn B.pn)
  rw [Plan.products, Batch.tileList_length]
  let A := count a (Q*s)
  let D := count b s
  calc
    A*D*B.cost*n*(n*n) = A*n*(D*n)*(B.cost*n) := by ac_rfl
    _ ≤ A*n*(D*n)*(Q*s*s*(n+3)) := Nat.mul_le_mul_left _ h
    _ = (A*(Q*s)*n)*(D*s*n)*(n+3) := by ac_rfl
    _ ≤ a*(n+1)*(b*(n+1))*(n+3) :=
      Nat.mul_le_mul_right _ (Nat.mul_le_mul (pad a ha) (pad b hb))
    _ = a*b*((n+1)*(n+1)*(n+3)) := by ac_rfl
    _ ≤ a*b*(n*n*(n+15)) := Nat.mul_le_mul_left _ (overhead B.pn)
    _ = a*b*(n+15)*(n*n) := by ac_rfl

end ThinMatmul.Panel
