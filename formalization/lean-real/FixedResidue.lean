import RamCharged

/-! A Gaussian product over a power of two is four scalar modular
products. Combine the residues before centering, so that the accuracy
bound concerns only the two components of the final answer. -/
set_option autoImplicit false
set_option maxHeartbeats 850000
set_option maxRecDepth 4200
namespace ThinMatmul.WordRAM.Fixed
open PackedRam (width lanes rowOrder times matrix)
open PackedRam.Integer (bits bits_bound room recover magnitude center map_rows)
open Straight (Grid)
open Signed (coeff encodeInt)
variable {n m d e f a b c v H C h k W L D t : ℕ}

abbrev Pair := ℤ × ℤ
abbrev Array2 (a b : ℕ) := Grid a b → Pair
abbrev Run := List ℕ → List ℕ → List ℕ

def modulus (n H : ℕ) := 2^bits (2*n) H

theorem legal (n H : ℕ) : 2 ≤ modulus n H :=
  Nat.pow_le_pow_right (by decide : 0<2) (show 1 ≤ bits (2*n) H by unfold bits; omega)

theorem least (n H : ℕ) :
    4*n*H^2 < modulus n H ∧ ∀ t : ℕ, 0 < t → 4*n*H^2 < 2^t → bits (2*n) H ≤ t := by
  rw [show 4*n = 2*(2*n) by omega]
  exact ⟨room _ _, fun _ => PackedRam.Integer.minimal⟩

def Bounded (H : ℕ) (x : Array2 d e) :=
  ∀ i, (x i).1.natAbs ≤ H ∧ (x i).2.natAbs ≤ H

def dot (x : Array2 d e) (y : Array2 e f) : Array2 d f :=
  let p := fun (r s : Pair → ℤ) => matrix (times ℤ) (r ∘ x) (s ∘ y)
  fun i => (p Prod.fst Prod.fst i - p Prod.snd Prod.snd i,
    p Prod.fst Prod.snd i + p Prod.snd Prod.fst i)

theorem components (x : Array2 d e) (y : Array2 e f)
    (hx : Bounded H x) (hy : Bounded H y) :
    Bounded (2*e*H^2) (dot x y) := by
  have x₁ := fun i => (hx i).1
  have x₂ := fun i => (hx i).2
  have y₁ := fun i => (hy i).1
  have y₂ := fun i => (hy i).2
  intro i
  rw [mul_assoc,two_mul]
  exact ⟨(Int.natAbs_sub_le _ _).trans (Nat.add_le_add
      (magnitude (Prod.fst ∘ x) (Prod.fst ∘ y) i x₁ y₁)
      (magnitude (Prod.snd ∘ x) (Prod.snd ∘ y) i x₂ y₂)),
    (Int.natAbs_add_le _ _).trans (Nat.add_le_add
      (magnitude (Prod.fst ∘ x) (Prod.snd ∘ y) i x₁ y₂)
      (magnitude (Prod.snd ∘ x) (Prod.fst ∘ y) i x₂ y₁))⟩

def rpart (m : ℕ) (a b : ℕ) := center m (((a:ℤ) - b) % m)
def ipart (m : ℕ) (a b : ℕ) := center m (((a:ℤ) + b) % m)

theorem real_part (a b : ℤ) (ha : (a-b).natAbs ≤ 2*n*H^2) :
    let q := modulus n H
    rpart q (encodeInt q a) (encodeInt q b) = a-b := by
  have p := legal n H
  dsimp only [rpart,encodeInt]
  rw [Int.toNat_of_nonneg (Int.emod_nonneg _ (by omega)),
    Int.toNat_of_nonneg (Int.emod_nonneg _ (by omega)),← Int.sub_emod]
  apply PackedRam.Integer.recover
  exact (Nat.mul_le_mul_left 2 ha).trans_lt (by rw [←mul_assoc];exact room _ _)

theorem imag_part (a b : ℤ) (ha : (a+b).natAbs ≤ 2*n*H^2) :
    let q := modulus n H
    ipart q (encodeInt q a) (encodeInt q b) = a+b := by
  have p := legal n H
  dsimp only [ipart,encodeInt]
  rw [Int.toNat_of_nonneg (Int.emod_nonneg _ (by omega)),
    Int.toNat_of_nonneg (Int.emod_nonneg _ (by omega)),← Int.add_emod]
  apply PackedRam.Integer.recover
  exact (Nat.mul_le_mul_left 2 ha).trans_lt (by rw [←mul_assoc];exact room _ _)

theorem zip_rows {A B C : Type} (op : A → B → C)
    (x : Grid d f → A) (y : Grid d f → B) :
    List.zipWith op (rowOrder x) (rowOrder y) = rowOrder (fun i => op (x i) (y i)) := by
  have w {U : Type} (p : Grid d f → U) :
      rowOrder p = (rowOrder id).map p := (map_rows p id).symm
  rw [w x,w y,w (fun i => op (x i) (y i)), List.zipWith_map]
  generalize rowOrder (id : Grid d f → Grid d f) = l
  induction l <;> simp_all

def multiply (F : Run) (n H : ℕ) (x y : List Pair) :=
  let q := modulus n H
  let p := fun (r s : Pair → ℤ) => F (x.map (encodeInt q ∘ r)) (y.map (encodeInt q ∘ s))
  List.zipWith Prod.mk
    (List.zipWith (rpart q) (p Prod.fst Prod.fst) (p Prod.snd Prod.snd))
    (List.zipWith (ipart q) (p Prod.fst Prod.snd) (p Prod.snd Prod.fst))

def Scalar (d e f H : ℕ) (F : Run) :=
  ∀ (x : Grid d e → ℤ) (y : Grid e f → ℤ),
    let enc := encodeInt (modulus e H)
    F ((rowOrder x).map enc) ((rowOrder y).map enc) =
      (rowOrder (matrix (times ℤ) x y)).map enc

theorem combine {F : Run} (hF : Scalar d e f H F) (x : Array2 d e) (y : Array2 e f)
    (hx : Bounded H x) (hy : Bounded H y) :
    multiply F e H (rowOrder x) (rowOrder y) = rowOrder (dot x y) := by
  have pass (r s : Pair → ℤ) :
      F ((rowOrder x).map (encodeInt (modulus e H) ∘ r))
        ((rowOrder y).map (encodeInt (modulus e H) ∘ s)) =
        rowOrder (encodeInt (modulus e H) ∘ matrix (times ℤ) (r ∘ x) (s ∘ y)) := by
    rw [←List.map_map,←List.map_map,map_rows r,map_rows s]
    exact (hF (r ∘ x) (s ∘ y)).trans (map_rows _ _)
  simp only [multiply,pass,zip_rows]
  apply congrArg rowOrder
  funext i
  exact Prod.ext (real_part _ _ (components x y hx hy i).1)
    (imag_part _ _ (components x y hx hy i).2)

end ThinMatmul.WordRAM.Fixed
