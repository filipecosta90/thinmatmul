import RamMonic

/-! Reduce basis products over the given polynomial. The proof works
for every p ≥ 2 and every monic polynomial. Evaluating at a root in any
commutative ring preserves the result. -/
namespace ThinMatmul.WordRAM
open PackedRam (width width_bounds lanes lane_bits blocks blocks_bounds blocks_min)
open Straight (Grid MM)
namespace Monic
variable {p r n s g h C a b c : ℕ}


variable {K : Type} [CommRing K]

def value (φ : ZMod p →+* K) (θ : K) (v : V p r) := ∑ i : Fin r, φ (v i) * θ^i.val

def Root (φ : ZMod p →+* K) (θ : K) (Q : List ℕ) (r : ℕ) :=
  θ^r + value φ θ (coefs p r Q) = 0

theorem value_sum {I : Type} [Fintype I] (φ : ZMod p →+* K) (θ : K)
    (f : I → ZMod p) (v : I → V p r) :
    value φ θ (fun j => ∑ i, f i * v i j) =
      ∑ i, φ (f i) * value φ θ (v i) := by
  simp only [value,map_sum,map_mul,Finset.sum_mul,Finset.mul_sum,mul_assoc]
  exact Finset.sum_comm

theorem value_neg (φ : ZMod p →+* K) (θ : K) (v : V p r) :
    value φ θ (fun j => -v j) = - value φ θ v := by
  simp [value,neg_mul]

theorem value_basis (φ : ZMod p →+* K) (θ : K) (i : Fin r) :
    value φ θ (Pi.single i 1) = θ^i.val := by
  simp [value,Pi.single_apply,apply_ite φ,ite_mul]

theorem powers_value (hp : 0 < p) (φ : ZMod p →+* K) (θ : K)
    (Q : List ℕ) (root : Root φ θ Q r) (n i : ℕ) (hi : i < r+n) :
    value φ θ (vector p r (powers p r Q n) i) = θ^i := by
  induction n generalizing i with
  | zero =>
    rw [powers,initial_row (r:=r) (i:=⟨i,hi⟩)]
    exact value_basis φ θ _
  | succ n ih =>
    by_cases old : i < r+n
    · rw [powers_old Q old]
      exact ih i old
    rw [show i = r+n by omega]
    have step := funext (powers_last (r:=r) hp Q n)
    rw [step,value_neg,value_sum]
    have sub (j : Fin r) :
        value φ θ (vector p r (powers p r Q n) (n+j.val)) = θ^j.val*θ^n := by
      rw [ih _ (by omega),add_comm n,pow_add]
    simp only [sub,← mul_assoc,← Finset.sum_mul]
    change -(value φ θ (coefs p r Q)*θ^n) = _
    rw [← neg_mul,← eq_neg_of_add_eq_zero_left root,pow_add]

def rows (p r : ℕ) (Q : List ℕ) (i j : Fin r) :=
  vector p r (powers p r Q r) (i.val+j.val)

def op (p r : ℕ) (Q : List ℕ) : V p r →+ V p r →+ V p r where
  toFun x := {
    toFun y k := ∑ i, x i * (∑ j, y j * rows p r Q i j k)
    map_add' := by
      intro y z
      funext k
      simp only [Pi.add_apply,add_mul,Finset.sum_add_distrib,mul_add]
    map_zero' := by funext k;simp }
  map_add' := by
    intro y z
    ext x k
    simp only [AddMonoidHom.add_apply,AddMonoidHom.coe_mk,ZeroHom.coe_mk,
      Pi.add_apply,add_mul,Finset.sum_add_distrib]
  map_zero' := by ext x k;simp

theorem op_basis (p r : ℕ) (Q : List ℕ) (i j : Fin r) :
    op p r Q (Pi.single i 1) (Pi.single j 1) = rows p r Q i j := by
  funext k
  simp [op,Pi.single_apply,ite_mul]

theorem value_mul (hp : 0 < p) (φ : ZMod p →+* K) (θ : K)
    (Q : List ℕ) (root : Root φ θ Q r) (x y : V p r) :
    value φ θ (op p r Q x y) = value φ θ x * value φ θ y := by
  change value φ θ (fun k => ∑ i, x i * (∑ j, y j * rows p r Q i j k)) = _
  rw [value_sum]
  have single (i j : Fin r) : value φ θ (rows p r Q i j) = θ^i.val * θ^j.val := by
    rw [rows,powers_value hp φ θ Q root _ _ (by omega),pow_add]
  unfold value at *
  rw [Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro i _
  rw [mul_assoc]
  congr 1
  change value φ θ (fun k => ∑ j, y j * rows p r Q i j k) = _
  rw [value_sum,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro j _
  rw [show value φ θ (rows p r Q i j) = θ^i.val*θ^j.val from single i j]
  ring

end Monic
end ThinMatmul.WordRAM
