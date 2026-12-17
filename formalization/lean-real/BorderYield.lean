import BorderMarch
/-! Recovery after an arbitrary number of coarse groups. The debit
uses the largest bundle order and the number of grid keys, regardless
of the number of branches or the number of entering copies. -/
set_option autoImplicit false
set_option maxHeartbeats 1350000
noncomputable section
namespace ThinMatmul.Border
open Grid
universe l
variable {K : Type l} [Field K] {I : Type} {B : ℕ} {v u z : Box}

theorem AtOne.leave {A : Tensor K} (h : AtOne A) (R : Tensor K) :
    Deg (A.prod R) R := by
  obtain ⟨i,j,k,e⟩ := h
  exact Deg.select (fun x => (i,x)) (fun y => (j,y)) (fun z => (k,z))
    (fun x y z => by simp [Tensor.prod,e])

namespace March

def output (U : Stack I) (W : Box) := ((U.keys.filter fun i => take W (U.dots i)).map U.count).sum

theorem actual (U : Stack I) (W : Box) :
    U.paid (fun i => if take W (U.dots i) then 1 else 0) = (output U W:ℝ) := by
  unfold Stack.paid output
  rw [← totalWeight.naturals,totalWeight.filter]
  simp [mul_ite]

theorem extract (U : Stack I) (W : Box) (pos : ∀ i, 0 < z i)
    (R : Tensor K) (o : I → Fin 3) :
    Deg (U.full (component z o R)) (source R W (output U W)) := by
  refine (Deg.filterList _ (fun i => take W (U.dots i)) (U.item _)).trans ?_
  refine Deg.pool _ _ U.count ?_
  intro i hi
  have ok : ∀ k, W k ≤ U.dots i k := of_decide_eq_true (List.mem_filter.mp hi).2
  exact (trim ((constant K _ (o i) (pos _)).leave R) ok).keep _

def cells (B : ℕ) := 3*(B+1)^3

theorem occupied (p : Pitch v u) (U : Stack I) (o : I → Fin 3) (B : ℕ) :
    (p.result U o B).keys.length ≤ cells B := by
  let T := p.result U o B
  have bound := (List.toFinset_card_of_nodup T.distinct).symm.le.trans (Finset.card_le_univ _)
  simpa [Grid.card,cells] using bound

private theorem add_debit {a b n : ℝ} {t k p q : ℕ} (pay : gamma*a ≤ b+k)
    (prior : gamma^t*b ≤ n+t*p) (drop : k ≤ q) (large : p ≤ q) :
    gamma^(t+1)*a ≤ n+(t+1:ℕ)*q := by
  have gp := gamma_range
  have x := mul_le_mul_of_nonneg_left pay (pow_nonneg gp.1.le t)
  have y := mul_le_of_le_one_left (Nat.cast_nonneg (α:=ℝ) k) (pow_le_one₀ gp.1.le gp.2 (n:=t))
  have z : (t:ℝ)*p ≤ (t:ℝ)*q := mul_le_mul_of_nonneg_left (Nat.cast_le.mpr large) (Nat.cast_nonneg _)
  rw [pow_succ]
  push_cast
  linarith only [x,y,z,prior,show (k:ℝ) ≤ q by exact_mod_cast drop]

theorem harvest (a : March v z) (R : Tensor K) (U : Stack I) (o : I → Fin 3)
    (W : Box) (pos : ∀ i, 0 < z i) (ok : a.Fits B U o)
    (small : U.keys.length ≤ cells B) :
    ∃ n : ℕ, Deg (U.full (component v o R)) (source R W n) ∧
      gamma^a.length*U.paid (a.back B W U o) ≤
        (n:ℝ)+a.length*(↑(cells B*a.peak):ℝ) := by
  induction a generalizing I with
  | done =>
    refine ⟨_,extract U W pos R o,?_⟩
    rw [length,back,actual]
    simp
  | push p a ih =>
    obtain ⟨fit,ok⟩ := ok
    obtain ⟨n,ready,count⟩ := ih (p.result U o B) Prod.fst pos ok (occupied p U o B)
    refine ⟨n,(fit.play R).trans ready,?_⟩
    rw [length,back]
    have pay := p.price U o B _ (fun j => (a.bounds B W (p.result U o B) Prod.fst j).1)
      (fun j => (a.bounds B W (p.result U o B) Prod.fst j).2)
    rw [← Nat.cast_mul] at pay
    exact add_debit pay count (Nat.mul_le_mul small (le_max_left _ _))
      (Nat.mul_le_mul_left _ (le_max_right _ _))

def seed (V : Box) (n : ℕ) : Stack Unit := ⟨[()],by simp,fun _ => V,fun _ => n⟩

theorem returned (a : March v z) (R : Tensor K) (n : ℕ) (j : Fin 3)
    (V W : Box) (pos : ∀ i, 0 < z i) (fund : ∀ i, 0 < V i)
    (ok : a.Fits B (seed V n) (fun _ => j)) :
    ∃ m : ℕ, Deg (source ((physical K v j).prod R) V n) (source R W m) ∧
      gamma^a.length*n*a.ideal W 0 j (logs V) ≤
        (m:ℝ)+a.length*cells B*a.peak := by
  have room : (seed V n).keys.length ≤ cells B := by
    change 1 ≤ 3*(B+1)^3
    exact Nat.mul_pos (by decide) (by positivity)
  obtain ⟨m,h,c⟩ := a.harvest R _ _ W pos ok room
  refine ⟨m,(Deg.extend _).trans h,?_⟩
  have inc := a.dominated (seed V n) _ ok W () (by simp [seed]) (Within.first fund)
  have g := gamma_range.1
  simp only [Stack.paid,totalWeight,seed,List.map_cons,List.map_nil,List.sum_cons,
    List.sum_nil,add_zero,Nat.cast_mul] at c
  rw [mul_assoc, mul_assoc (a.length:ℝ)]
  refine le_trans ?_ c
  exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left inc (Nat.cast_nonneg _))
    (pow_nonneg g.le _)

end March
end ThinMatmul.Border
