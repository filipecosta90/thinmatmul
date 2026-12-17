import ThinMatmul.PackedRestrictionRows
import ThinMatmul.Interpolate

/-!
Independent evaluation points in the columns. We allow a larger
point count than the convolution length. All three linear forms
are products of the one-column evaluation or interpolation entries.
-/
namespace ThinMatmul.PackedRestriction
open Lean.Grind MultiTensor
open ScanCircuit (sumOn)
universe u
variable {K : Type u} [Field K] {A L P : Nat → Nat} {d : Nat} {x y z : Row}

abbrev Eval (P : Nat → Nat) : Nat → Type
  | 0 => Unit
  | d+1 => Eval P d × Fin (P d)

def evalEq (P : Nat → Nat) : (d : Nat) → DecidableEq (Eval P d)
  | 0 => inferInstanceAs (DecidableEq Unit)
  | d+1 =>
    letI := evalEq P d
    inferInstanceAs (DecidableEq (Eval P d × Fin (P d)))

instance (P : Nat → Nat) (d : Nat) : DecidableEq (Eval P d) := evalEq P d

def points (P : Nat → Nat) : (d : Nat) → List (Eval P d)
  | 0 => [()]
  | d+1 => PackedDigit.cross (points P d) (List.finRange (P d))

theorem points_nd (P : Nat → Nat) (d : Nat) : (points P d).Nodup := by
  induction d with
  | zero => simp [points]
  | succ d ih => exact PackedDigit.cross_nodup ih (List.nodup_finRange _)

theorem points_length (P : Nat → Nat) (d : Nat) :
    (points P d).length = ((List.range d).map P).prod := by
  induction d with
  | zero => rfl
  | succ d ih => simp [points,PackedDigit.cross_length,ih,List.range_succ]

abbrev Samples (K : Type u) (P : Nat → Nat) := ∀ i, Fin (P i) → K

def evaluate (q : Samples K P) (x : Row) : {d : Nat} → Eval P d → K
  | 0, _ => 1
  | d+1, (t,j) => evaluate q x t * q d j ^ (x d).toNat

def interpolate (q : Samples K P) (z : Row) : {d : Nat} → Eval P d → K
  | 0, _ => 1
  | d+1, (t,j) => interpolate q z t * Interpolate.decode (q d) (z d).toNat j

def contribution (q : Samples K P) (x y z : Row) (t : Eval P d) :=
  evaluate q x t * evaluate q y t * interpolate q z t

def ColumnsMatch (x y z : Row) (d : Nat) :=
  ∀ i < d, (x i).toNat + (y i).toNat = (z i).toNat

open Classical in
theorem interpolate_columns (q : Samples K P)
    (distinct : ∀ i < d, Function.Injective (q i))
    (room : ∀ i < d, (x i).toNat + (y i).toNat < P i) :
    sumOn (points P d) (contribution q x y z) =
      if ColumnsMatch x y z d then 1 else 0 := by
  induction d with
  | zero =>
    rw [ite_eq_left (show ColumnsMatch x y z 0 from fun _ h => (Nat.not_lt_zero _ h).elim)]
    change (1:K)*1*1 + 0 = 1
    grind
  | succ d ih =>
    let c := fun j => q d j ^ (x d).toNat * q d j ^ (y d).toNat *
      Interpolate.decode (q d) (z d).toNat j
    have h := separate (points P d) (List.finRange (P d)) (contribution q x y z) c
    have step : sumOn (List.finRange (P d)) c =
        if (x d).toNat + (y d).toNat = (z d).toNat then (1:K) else 0 :=
      Interpolate.monomial _ (distinct d (by omega)) _ _ _ (room d (by omega))
    have tail := ih (fun i hi => distinct i (by omega)) (fun i hi => room i (by omega))
    rw [step,tail] at h
    have e : ColumnsMatch x y z (d+1) ↔
        ColumnsMatch x y z d ∧ (x d).toNat + (y d).toNat = (z d).toNat := by
      constructor
      · exact fun f => ⟨fun i hi => f i (by omega),f d (by omega)⟩
      · intro f i hi
        by_cases eq : i = d
        · subst i; exact f.2
        · exact f.1 i (by omega)
    refine Eq.trans ?_ (h.trans ?_)
    · apply congr_sum
      rintro ⟨t,j⟩ _
      simp only [contribution,evaluate,interpolate,c]
      grind
    · simp only [e]
      split <;> split <;> simp_all only [and_true,and_false,↓reduceIte,
        Semiring.mul_one, Semiring.mul_zero]

theorem full_match (hx : x ∈ box A d) (hy : y ∈ box L d)
    (hz : z ∈ box (fun i => A i + L i - 1) d) :
    ColumnsMatch x y z d ↔ z = (fun i => x i + y i) := by
  rw [box_spec] at *
  constructor
  · intro eq
    funext i
    by_cases h : i < d
    · have := hx.1 i h; have := hy.1 i h; have := hz.1 i h
      have := eq i h
      omega
    · rw [hx.2 i (by omega),hy.2 i (by omega),hz.2 i (by omega)]
      rfl
  · intro eq i h
    have := hx.1 i h; have := hy.1 i h
    rw [eq]; dsimp only; omega

open Classical in
theorem box_convolution (q : Samples K P)
    (distinct : ∀ i < d, Function.Injective (q i))
    (room : ∀ i < d, A i + L i - 1 ≤ P i)
    (hx : x ∈ box A d) (hy : y ∈ box L d) (hz : z ∈ box (fun i => A i + L i - 1) d) :
    sumOn (points P d) (contribution q x y z) =
      if z = (fun i => x i + y i) then 1 else 0 := by
  have wide : ∀ i < d, (x i).toNat + (y i).toNat < P i := by
    intro i hi
    have := (box_spec.mp hx).1 i hi
    have := (box_spec.mp hy).1 i hi
    have := room i hi
    omega
  rw [interpolate_columns q distinct wide]
  simp only [full_match hx hy hz]

end ThinMatmul.PackedRestriction
