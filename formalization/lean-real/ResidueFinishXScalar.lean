import PrintGrid

/-! Reconstruct the grid normalization numerator from the second
list of column orders. Every forward column has numerator one. -/
set_option autoImplicit false
set_option maxHeartbeats 1200000
set_option maxRecDepth 7300
namespace ThinMatmul.IntegralAlgebra.Modular.Expr.Select.Numeric
open PackedRestriction (Dimensions Row)
open PackedFourier (Table)
open BodyColumns (Ready)
open ColumnX (Supply Code)
attribute [local instance] Lean.Grind.Semiring.natCast
variable {M n C c d i j k u : ℕ} {hm : 0 < M} {S T : Type}
    {P A L : Dimensions} {q : Table (K hm) P d}
    {ok : S → Prop} {p : S → T} {F : S → T → K hm}

theorem recast_length (e : i = j) (x : Code hm n k j ok p F) :
    (Eq.mpr (congrArg (fun l => Code hm n k l ok p F) e) x).scalar.cleared =
      x.scalar.cleared := by subst i; rfl

theorem recast_exp (e : i = j) (v : Code hm n i k ok p F = Code hm n j k ok p F) (x : Code hm n i k ok p F) :
    (Eq.mp v x).scalar.cleared =
      x.scalar.cleared := by subst i; rfl

def product (M : ℕ) (a : ℕ → ℕ) : ℕ → ℕ
  | 0 => 1
  | j+1 => product M a j * (M / a j)

theorem product_small (M : ℕ) (a : ℕ → ℕ) (k : ℕ) :
    product M a k ≤ M^k := by
  induction k with
  | zero => simp [product]
  | succ k ih =>
    rw [product,pow_succ]
    exact Nat.mul_le_mul ih (Nat.div_le_self ..)

variable (s : Supply hm n P d q) (r : Ready hm C c P d q)
    (a : Fin 3) (x : S → Row) (fits : ∀ i, ok i → ∀ j < d, (x i j).toNat < P a j)

theorem direct_one (w : ℕ) (hw : w ≤ d) : (s.read r a x fits w hw).scalar.cleared = 1 := by
  induction w with
  | zero =>
    change (M:E M)^0 = _
    exact Lean.Grind.Semiring.pow_zero _
  | succ w ih =>
    erw [Supply.read,recast_length (ColumnX.charge_succ P a w)]
    change (s.read r a x fits w (Nat.le_of_succ_le hw)).scalar.cleared * (M:E M)^0 = _
    rw [ih,Lean.Grind.Semiring.pow_zero,Lean.Grind.Semiring.mul_one]

theorem recover_product (w : ℕ) (hw : w ≤ d) :
    (s.recover r a x fits w hw).scalar.cleared = (product M (P a) w : E M) := by
  induction w with
  | zero =>
    change (M:E M)^0 = ((1:ℕ):E M)
    rw [Lean.Grind.Semiring.pow_zero,Lean.Grind.Semiring.natCast_one]
  | succ w ih =>
    erw [Supply.recover,recast_length (ColumnX.charge_succ P a w)]
    change (s.recover r a x fits w (Nat.le_of_succ_le hw)).scalar.cleared *
      ((M/P a w:ℕ):E M) = _
    rw [ih,product,Lean.Grind.Semiring.natCast_mul]

theorem scalar_product (room : Ready.Room A L P d) :
    (s.left r room).scalar.cleared = (product M (P 1) d : E M) := by
  simp only [Supply.left,Code.revalue]
  erw [recast_exp (Nat.zero_add d),recast_exp (congrArg (fun u => 0+u) (Nat.add_zero d))]
  simp only [Code.times,IntegralLayers.Coeff.times,direct_one,recover_product,
    Lean.Grind.Semiring.mul_one,Lean.Grind.Semiring.one_mul]

end ThinMatmul.IntegralAlgebra.Modular.Expr.Select.Numeric
