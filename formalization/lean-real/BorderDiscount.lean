import BorderStack

/-! An optional rational discount followed by a cutoff on the number
of remaining copies. Bounds include the floor, the discarded keys and
unequal weights per copy. No assumption on the number of histories. -/
set_option autoImplicit false
set_option maxHeartbeats 760000
noncomputable section
namespace ThinMatmul.Border
universe u
variable {K : Type u} [Field K] {I J : Type} {s : ℕ}

def totalWeight (l : List I) (w : I → ℝ) := (l.map w).sum

theorem totalWeight.mono (l : List I) {p q : I → ℝ} (h : ∀ i ∈ l, p i ≤ q i) :
    totalWeight l p ≤ totalWeight l q := by
  induction l with
  | nil => exact le_rfl
  | cons i l ih =>
    unfold totalWeight
    rw [List.map_cons,List.sum_cons,List.map_cons,List.sum_cons]
    exact add_le_add (h i (by simp)) (ih (fun j hj => h j (List.mem_cons_of_mem _ hj)))

theorem totalWeight.factor (l : List I) (p : I → ℝ) (r : ℝ) :
    totalWeight l (fun i => r*p i) = r*totalWeight l p := by
  unfold totalWeight
  induction l <;> simp_all [mul_add]

theorem totalWeight.constant (l : List I) (r : ℝ) :
    totalWeight l (fun _ => r) = l.length*r := by
  unfold totalWeight
  induction l <;> simp_all [add_mul,add_comm]

theorem totalWeight.nonnegative (l : List I) {p : I → ℝ} (h : ∀ i ∈ l, 0 ≤ p i) :
    0 ≤ totalWeight l p := by
  simpa [constant] using totalWeight.mono l (p:=fun _ => 0) h

def Stack.area (U : Stack I) (p : I → ℝ) :=
  totalWeight U.keys (fun i => U.count i*p i)

structure Discount where
  num : ℕ
  den : ℕ
  bounded : num ≤ den
  positive : 0 < den
  cut : ℕ

namespace Discount
variable (d : Discount) (n : ℕ)

def rate := (d.num:ℝ) / d.den
def count := n*d.num/d.den

theorem limit : d.count n ≤ n :=
  Nat.div_le_of_le_mul (by rw [Nat.mul_comm d.den];exact Nat.mul_le_mul_left _ d.bounded)

theorem nonneg : 0 ≤ d.rate := by unfold rate;positivity

theorem floor : d.rate*n < d.count n + (1:ℝ) := by
  have f := Nat.div_lt_iff_lt_mul d.positive |>.mp (Nat.lt_succ_self (d.count n))
  rw [rate,div_mul_eq_mul_div,div_lt_iff₀ (by exact_mod_cast d.positive : (0:ℝ) < d.den)]
  rw [mul_comm (d.num:ℝ)]
  exact_mod_cast (show n*d.num < (d.count n+1)*d.den from f)

theorem relative (alive : d.cut ≤ d.count n) :
    d.rate*n*d.cut ≤ d.count n*((d.cut:ℝ)+1) := by
  have a := mul_le_mul_of_nonneg_right (d.floor n).le (Nat.cast_nonneg (α:=ℝ) d.cut)
  linarith [show (d.cut:ℝ) ≤ d.count n by exact_mod_cast alive]

def select (V : Stack J) : Stack J where
  keys := V.keys.filter fun j => decide (d.cut ≤ d.count (V.count j))
  distinct := V.distinct.filter _
  dots := V.dots
  count j := d.count (V.count j)

theorem picked (V : Stack J) (j : J) :
    j ∈ (d.select V).keys ↔ j ∈ V.keys ∧ d.cut ≤ d.count (V.count j) := by
  simp [select]

theorem lost {p : J → ℝ} {B : ℝ} (V : Stack J) (nn : 0 ≤ B)
    (cap : ∀ j ∈ V.keys, p j ≤ B) :
    d.rate * totalWeight (V.keys.filter fun j => decide (d.count (V.count j) < d.cut))
      (fun j => (V.count j:ℝ)*p j) ≤ V.keys.length * ((d.cut:ℝ)*B) := by
  rw [← totalWeight.factor]
  have bound := totalWeight.mono
    (V.keys.filter fun j => decide (d.count (V.count j) < d.cut))
    (p:=fun j => d.rate*((V.count j:ℝ)*p j)) (q:=fun _ => (d.cut:ℝ)*B)
  refine (bound ?_).trans ?_
  · intro j hj
    obtain ⟨ha,hj⟩ := List.mem_filter.mp hj
    have f := of_decide_eq_true hj
    have l : d.rate*V.count j ≤ d.cut := (d.floor _).le.trans (by exact_mod_cast f)
    rw [← mul_assoc]
    exact mul_le_mul_of_nonneg_right l nn |>.trans' (mul_le_mul_of_nonneg_left
      (cap j ha) (mul_nonneg d.nonneg (Nat.cast_nonneg _)))
  rw [totalWeight.constant]
  gcongr
  exact List.length_filter_le ..

theorem loss {p : J → ℝ} {B : ℝ} (V : Stack J) (nn : 0 ≤ B)
    (cap : ∀ j ∈ V.keys, p j ≤ B) :
    d.rate * V.area p ≤ (d.select V).area p + V.keys.length * (((d.cut:ℝ)+1)*B) := by
  let unit := fun j => (V.count j:ℝ)*p j
  let saved := fun j => (d.count (V.count j):ℝ)*p j
  let gate := fun j => decide (d.cut ≤ d.count (V.count j))
  change d.rate*totalWeight V.keys unit ≤ totalWeight (V.keys.filter gate) saved + _
  have go (l : List J) (h : ∀ j ∈ l, p j ≤ B) :
      d.rate*totalWeight l unit ≤ totalWeight (l.filter gate) saved + l.length*(((d.cut:ℝ)+1)*B) := by
    induction l with
    | nil => simp [totalWeight]
    | cons j l ih =>
      have a := h j (by simp)
      have q := ih (fun i hi => h i (List.mem_cons_of_mem _ hi))
      have pre : d.rate*unit j ≤ d.rate*V.count j*B := by
        unfold unit
        rw [← mul_assoc]
        exact mul_le_mul_of_nonneg_left a (mul_nonneg d.nonneg (Nat.cast_nonneg _))
      simp only [totalWeight,List.map_cons,List.sum_cons,List.length_cons,List.filter_cons,
        Nat.cast_add,Nat.cast_one]
      split
      · have jh : d.rate*unit j ≤ saved j + B := by
          unfold unit saved
          by_cases h : 0 ≤ p j
          · nlinarith only [a,mul_le_mul_of_nonneg_right (d.floor (V.count j)).le h]
          have lo : (d.count (V.count j):ℝ) ≤ d.rate*V.count j := by
            rw [rate,div_mul_eq_mul_div,le_div_iff₀ (by exact_mod_cast d.positive : (0:ℝ)<d.den)]
            rw [mul_comm (d.num:ℝ)]
            exact_mod_cast (Nat.div_mul_le_self (V.count j*d.num) d.den)
          nlinarith only [nn,mul_le_mul_of_nonpos_right lo (le_of_not_ge h)]
        simp only [List.map_cons,List.sum_cons]
        unfold totalWeight at q
        linarith only [q,jh,mul_nonneg (Nat.cast_nonneg (α:=ℝ) d.cut) nn]
      · rename_i dead
        have small : (d.count (V.count j):ℝ) < d.cut := by
          have e : ¬ d.cut ≤ d.count (V.count j) := fun t => dead (decide_eq_true t)
          exact_mod_cast lt_of_not_ge e
        have bad := mul_le_mul_of_nonneg_right ((d.floor (V.count j)).le.trans
          (add_le_add_left small.le (1:ℝ))) nn
        unfold totalWeight at q
        linarith only [q,pre,bad]
  exact go _ cap

end Discount

theorem Group.discount [DecidableEq J] (g : Group s I J) (U : Stack I) (V : Stack J)
    (F R : I → Tensor K) (G : J → Tensor K) (h : g.Ready U V F R G) (d : Discount) :
    Deg (U.full F) ((d.select V).full G) := by
  refine g.transfer U _ F R G ⟨h.begin,?_,?_,?_⟩
  · exact fun z e hit => h.finish z e ((d.picked V _).mp hit).1
  · exact fun z e hit => h.crop z e ((d.picked V _).mp hit).1
  · exact fun j hj => (d.limit _).trans (h.pay j ((d.picked V j).mp hj).1)
end ThinMatmul.Border
