import ThinMatmul.IntegralLayersSupport

/-!
# Identity padding and clearing the three legs

Delaying a path changes the exponent of its cleared output by exactly
the sum of the exponents of its padding layers. Three leg values
therefore pay the sum of their exponents, including the output leg.
-/
namespace ThinMatmul.IntegralLayers
open Lean.Grind Layer
universe u v
variable {R : Type u} {K : Type v} [CommRing R] [CommRing K]
    {h : Copies.Hom R K} {L : R} {P Q B : Nat} {S T U : Type}

def pad (fs : List (Factor h L S P)) (ms : List Nat) :=
  fs ++ ms.map (Factor.idle h L)

theorem pad_length (fs : List (Factor h L S P)) (ms : List Nat) :
    (pad fs ms).length = fs.length+ms.length := by simp [pad]

theorem pad_exp (fs : List (Factor h L S P)) (ms : List Nat) :
    exponent (pad fs ms) = exponent fs + ms.sum := by
  simp only [pad,exponent,List.map_append,List.sum_append,List.map_map]
  have e : (Factor.exponent ∘ (Factor.idle (P := P) (S := S) h L)) = id := rfl
  rw [e,List.map_id]

theorem pad_raw (fs : List (Factor h L S P)) (ms : List Nat) (x : S → K) :
    run (raw (pad fs ms)) x = run (raw fs) x := by
  rw [raw,pad,List.map_append,run_append]
  change run (raw (ms.map (Factor.idle h L))) (run (raw fs) x) = _
  generalize run (raw fs) x = v
  induction ms with
  | nil => rfl
  | cons a ms ih =>
    rw [List.map_cons,raw,List.map_cons]
    change run (raw (ms.map (Factor.idle h L))) (applyStep (Factor.idle h L a).raw v) = _
    rw [Factor.idle_raw]
    exact ih

theorem pad_integral (fs : List (Factor h L S P)) (ms : List Nat) (x : S → R) (s : S) :
    run (cleared (pad fs ms)) x s = L^ms.sum * run (cleared fs) x s := by
  rw [cleared,pad,List.map_append,run_append]
  change run (cleared (ms.map (Factor.idle h L))) (run (cleared fs) x) s = _
  generalize run (cleared fs) x = v
  induction ms generalizing v with
  | nil => rw [List.sum_nil,Semiring.pow_zero,Semiring.one_mul]; rfl
  | cons a ms ih =>
    rw [List.map_cons,cleared,List.map_cons]
    change run (cleared (ms.map (Factor.idle h L)))
      (applyStep (Factor.idle h L a).cleared v) s = _
    rw [Factor.idle_cleared,ih,List.sum_cons,Semiring.pow_add]
    grind

variable (X : List (Factor h L S P)) (Y : List (Factor h L T Q))
    (Z : List (Factor h L U B))

def total := exponent X + exponent Y + exponent Z

theorem total_bound (H : Nat) (hx : ∀ f ∈ X, f.exponent ≤ H)
    (hy : ∀ f ∈ Y, f.exponent ≤ H) (hz : ∀ f ∈ Z, f.exponent ≤ H) :
    total X Y Z ≤ (X.length+Y.length+Z.length)*H := by
  rw [Nat.add_mul,Nat.add_mul]
  exact Nat.add_le_add (Nat.add_le_add (bound X H hx) (bound Y H hy)) (bound Z H hz)

theorem polynomial {n a b : Nat} (len : X.length+Y.length+Z.length ≤ n^a)
    (hx : ∀ f ∈ X, f.exponent ≤ n^b) (hy : ∀ f ∈ Y, f.exponent ≤ n^b)
    (hz : ∀ f ∈ Z, f.exponent ≤ n^b) : total X Y Z ≤ n^(a+b) := by
  rw [Nat.pow_add]
  exact Nat.le_trans (total_bound X Y Z _ hx hy hz) (Nat.mul_le_mul_right _ len)

theorem three (x : S → R) (y : T → R) (z : U → R) (i : S) (j : T) (k : U) :
    h.map (run (cleared X) x i * run (cleared Y) y j * run (cleared Z) z k) =
    h.map L ^ total X Y Z *
      (run (raw X) (h.map ∘ x) i * run (raw Y) (h.map ∘ y) j * run (raw Z) (h.map ∘ z) k) := by
  rw [h.mul,h.mul,execution,execution,execution,total,Semiring.pow_add,Semiring.pow_add]
  grind

open GradedExpansion.Plan (sumOn sumOn_nil sumOn_cons)

def contraction {A : Type _} [CommRing A] (ls : List (S × T × U))
    (x : S → A) (y : T → A) (z : U → A) :=
  sumOn ls fun q => x q.1 * y q.2.1 * z q.2.2

theorem cleared_identity (ls : List (S × T × U)) (x : S → R) (y : T → R) (z : U → R) :
    h.map (contraction ls (run (cleared X) x) (run (cleared Y) y) (run (cleared Z) z)) =
      h.map L ^ total X Y Z * contraction ls
        (run (raw X) (h.map ∘ x)) (run (raw Y) (h.map ∘ y)) (run (raw Z) (h.map ∘ z)) := by
  unfold contraction
  induction ls with
  | nil => rw [sumOn_nil,sumOn_nil,h.zero,Semiring.mul_zero]
  | cons q ls ih =>
    rw [sumOn_cons,sumOn_cons,h.add,three,ih,Semiring.left_distrib]

theorem descend (inj : Function.Injective h.map)
    (ls : List (S × T × U)) (x : S → R) (y : T → R) (z : U → R) (target : R)
    (valid : contraction ls (run (raw X) (h.map ∘ x)) (run (raw Y) (h.map ∘ y))
      (run (raw Z) (h.map ∘ z)) = h.map target) :
    contraction ls (run (cleared X) x) (run (cleared Y) y) (run (cleared Z) z) =
      L ^ total X Y Z * target := by
  apply inj
  rw [cleared_identity,valid,h.mul,map_pow]

end ThinMatmul.IntegralLayers
