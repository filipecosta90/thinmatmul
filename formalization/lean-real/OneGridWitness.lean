import OneGridLimits
import OneGridFormula

/-! A witness records the formula, its ordinary keys, and the
networks for every batch size. Sum the decoder outputs across
columns, charging one extra addition per tile and output entry. -/
set_option autoImplicit false
set_option maxHeartbeats 700000
set_option maxRecDepth 5500
namespace ThinMatmul.OneGrid
open ScanCircuit MultiTensor GroupedRect FiniteFormula
open Copies (combine major minor join_split sum_blocks)
open Real Filter ShortListScale
noncomputable section
universe w
variable {K : Type w} [Field K] {N a b k u v e : ℕ} {Q : Type}

variable {η c W L : ℝ}

def tiles (N a b : ℕ) := count N a * count N b

structure Square (G : Plan K a b k e Q) (N : ℕ) (L η c W : ℝ) : Prop where
  size : L^(1/2-η) ≤ k ∧ k ≤ N ∧ (N:ℝ) ≤ L
  entries : Ordinary G
  valid : G.Correct
  rows : 0 < a
  left : N ≤ count N a * a
  inner : N ≤ count N b * b
  extra : 1 + (tiles N a b:ℝ)*e ≤ (N:ℝ)^2*L^(-c)
  terms : (tiles N a b:ℝ)*G.wires.size ≤ (N:ℝ)^2*L^η
  work : ∀ t : ℕ, logb 2 L ≤ t →
    ∃ H : G.Networks t 1,
      (tiles N a b:ℝ)*H.first.cost ≤ (t:ℝ)*N^2*W ∧
      (tiles N a b:ℝ)*((H.right.cost:ℝ)+H.decode.cost+a*k) ≤ (N:ℝ)^2*L^η

theorem Square.product_eq {G : Plan K a b k e Q} (z : Square G N L η c W)
    (X : Grid N N → K) (Y : Grid N k → K) (o : Grid N k) :
    product G z.rows z.left (count N b) X Y o =
      sumOn (List.finRange N) (fun j => X (o.1,j)*Y (j,o.2)) :=
  correct _ z.valid _ _ z.inner X Y o

theorem Square.first_form {G : Plan K a b k e Q} (z : Square G N L η c W)
    (X : Grid N N → K) (i : Fin (count N a)) (j : Fin (count N b)) (p : Grid a b) :
    first G X i j (.inl p) = 0 ∨ ∃ q : Grid N N, first G X i j (.inl p) = X q := by
  rw [entry G z.entries]
  unfold OneGrid.left Recipe.extend
  split
  · split
    · exact .inr ⟨_,rfl⟩
    · exact .inl rfl
  · exact .inl rfl

def Available (K : Type w) [Field K] (L η c W : ℝ) :=
  ∃ (N a b k e : ℕ) (Q : Type) (G : Plan K a b k e Q), Square G N L η c W

variable {F : Formula}
def height (F : Formula) := Nat.sqrt F.I
def side (F : Formula) := max (height F*F.x) (height F*F.y)
def mult (F : Formula) := tiles (side F) (height F*F.x) (height F*F.y)

theorem spans (h : Short.{w} (η/2) L c W F) :
    0 < height F*F.x ∧ 0 < height F*F.y ∧ F.k ≤ side F ∧ (side F:ℝ) ≤ L ∧
      (mult F:ℝ)*F.m ≤ 16*(side F:ℝ)^2 := by
  have hp : 0 < height F := Nat.sqrt_pos.mpr h.copies
  have hx := (le_min_iff.mp h.fits).1
  have hy := (le_min_iff.mp h.fits).2
  have p := Nat.mul_pos hp (h.nonempty.trans_le hx)
  have q := Nat.mul_pos hp (h.nonempty.trans_le hy)
  have le : (height F:ℝ) ≤ √(F.I:ℝ) := by
    apply Real.le_sqrt_of_sq_le
    rw [sq]
    exact_mod_cast Nat.sqrt_le _
  refine ⟨p,q,(hx.trans (Nat.le_mul_of_pos_left _ hp)).trans (le_max_left ..),?_,?_⟩
  · unfold side
    rw [Nat.cast_max,Nat.cast_mul,Nat.cast_mul]
    exact max_le ((mul_le_mul_of_nonneg_right le (by positivity)).trans h.rows)
      ((mul_le_mul_of_nonneg_right le (by positivity)).trans h.cols)
  · apply load p q (le_max_left ..) (le_max_right ..)
    rw [Formula.m,mul_assoc]
    exact ShortGrid.volume h.copies F.x F.y
end
end ThinMatmul.OneGrid
