import BorderSupport
/-! A finite induction step for arbitrary changes of the state space.
Both area bounds are pointwise, so the final selection of keys
can be made after the last merge. -/
set_option autoImplicit false
set_option maxHeartbeats 1200000
noncomputable section
namespace ThinMatmul.Border
variable {I J : Type} {s F : ℕ}

structure Law (I : Type) where
  U : Stack I
  p : I → ℝ
  mass : I → ℝ

def survival (F : ℕ) (τ : ℝ) := (1-Grid.loss F)^7*τ/(F:ℝ)^2

namespace Law
variable (L : Law I)
def total := totalWeight L.U.keys L.mass
def area := totalWeight L.U.keys (L.U.price L.p)

structure Sound (F t : ℕ) (A m τ δ : ℝ) : Prop where
  positive : ∀ i ∈ L.U.keys, 0 ≤ L.mass i
  cap : L.total ≤ 1
  kept : 1-t*δ ≤ L.total
  inventory : ∀ i ∈ L.U.keys, m*survival F τ^t ≤ L.U.count i
  lower : ∀ i ∈ L.U.keys, A*((1-Grid.loss F)^11)^t*L.mass i ≤ L.U.price L.p i
  upper : ∀ i ∈ L.U.keys, L.U.price L.p i ≤ A*(1+Grid.loss F)^t*L.mass i

def step [DecidableEq J] (g : Group s I J) (τ : ℝ) (W : J → Box) (q : J → ℝ) :
    Law J where
  U := (g.threshold τ).reached L.U W
  p := q
  mass := (g.threshold τ).send L.U L.mass

variable {L} {A m τ δ : ℝ} {t : ℕ}
theorem Sound.chosen (h : L.Sound F t A m τ δ) (take : I → Bool) :
    A*((1-Grid.loss F)^11)^t * totalWeight (L.U.keys.filter take) L.mass ≤
      totalWeight (L.U.keys.filter take) (L.U.price L.p) ∧
    totalWeight (L.U.keys.filter take) (L.U.price L.p) ≤
      A*(1+Grid.loss F)^t * totalWeight (L.U.keys.filter take) L.mass := by
  rw [← totalWeight.factor,← totalWeight.factor]
  exact ⟨totalWeight.mono _ (fun i hi => h.lower i (List.mem_filter.mp hi).1),
    totalWeight.mono _ (fun i hi => h.upper i (List.mem_filter.mp hi).1)⟩

theorem Sound.advance [DecidableEq J] [Fintype J] (h : L.Sound F t A m τ δ)
    (g : Group s I J) (W : J → Box) (q : J → ℝ)
    (sharp : (g.threshold τ).Measured L.U ((g.threshold τ).reached L.U W) F L.p q)
    (low : 0 ≤ τ) (nn : 0 ≤ δ)
    (tail : ∀ i ∈ L.U.keys, 1 - (δ - Fintype.card J*τ) ≤
      totalWeight (g.paths i) (g.series i).prob) :
    (L.step g τ W q).Sound F (t+1) A m τ δ := by
  have pos : 0 ≤ 1-Grid.loss F := by linarith [(Grid.range sharp.scale).2]
  have e := (Grid.range sharp.scale).1
  refine ⟨fun j _ => (g.threshold τ).send_nonneg L.U h.positive j,
    ((g.threshold τ).mass_cap L.U W h.positive).trans h.cap,?_,?_,?_,?_⟩
  · refine le_trans ?_ (g.mass_floor L.U W h.positive low tail)
    change 1 - ↑(t+1)*δ ≤ _*L.total
    push_cast
    linarith only [h.kept,mul_le_mul_of_nonneg_left h.cap nn]
  · intro j hj
    refine le_trans (le_of_eq ?_) (g.min_count L.U sharp low h.inventory hj)
    rw [pow_succ]
    unfold survival
    ring
  · intro j hj
    have l := (g.threshold τ).compare L.U h.lower j
    rw [Group.factor] at l
    refine le_trans ?_ (sharp.area j hj).1
    refine le_trans (le_of_eq ?_) (mul_le_mul_of_nonneg_left l (pow_nonneg pos _))
    change A*((1-Grid.loss F)^11)^(t+1)*((g.threshold τ).send L.U L.mass j) = _
    rw [pow_succ]
    ring
  · intro j hj
    have r := (g.threshold τ).compare L.U h.upper j
    rw [Group.factor] at r
    refine (sharp.area j hj).2.trans ?_
    refine (mul_le_mul_of_nonneg_left r (by positivity : 0 ≤ 1+Grid.loss F)).trans_eq ?_
    change _ = A*(1+Grid.loss F)^(t+1)*((g.threshold τ).send L.U L.mass j)
    rw [pow_succ]
    ring

def start (V : Box) (count : ℕ) (price : ℝ) : Law Unit :=
  ⟨⟨[()],by simp,fun _ => V,fun _ => count⟩,fun _ => price,fun _ => 1⟩

theorem initial (V : Box) (count : ℕ) (price τ δ : ℝ) (F : ℕ) :
    (start V count price).Sound F 0 (count*price) count τ δ := by
  constructor <;> simp [start,total,totalWeight,Stack.price]

end Law
end ThinMatmul.Border
