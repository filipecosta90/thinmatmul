import TossRootMoment

/-! The explicit union over the finite dyadic schedule includes the
empty prefix and the complete history. -/
set_option autoImplicit false
set_option maxHeartbeats 750000
set_option maxRecDepth 6000
namespace ThinMatmul.Border.Tail.Toss.Root
open Real
open Occupancy (duration occupy)
open Gains (A B)
noncomputable section
variable {δ σ x t c C L : ℝ} {n k : ℕ} {ts : List ℝ} {a b : Jobs} {w : List Bool}


def alarm (σ L d : ℝ) (p : Data) :=
  fail σ L d .side p + fail σ L d .width p + fail σ L d .residual p

structure Calm (σ L d : ℝ) (p : Data) : Prop where
  side : |value σ .side d p| ≤ radius L d
  width : |value σ .width d p| ≤ radius L d
  residual : |value σ .residual d p| ≤ radius L d
  corrected : |value σ .residual d p| ≤ 1024*L

theorem alarm_ok (σ L d : ℝ) (p : Data) :
    0 ≤ alarm σ L d p ∧ (Calm σ L d p ∨ 1 ≤ alarm σ L d p) := by
  have a := fail_nonneg σ L d .side p
  have b := fail_nonneg σ L d .width p
  have c := fail_nonneg σ L d .residual p
  refine ⟨add_nonneg (add_nonneg a b) c,?_⟩
  rcases lt_or_ge (alarm σ L d p) 1 with h|h
  · left
    have h₁ : fail σ L d .side p < 1 := by unfold alarm at h;linarith
    have h₂ : fail σ L d .width p < 1 := by unfold alarm at h;linarith
    have h₃ : fail σ L d .residual p < 1 := by unfold alarm at h;linarith
    have hit (m : Axis) (hm : fail σ L d m p < 1) : |value σ m d p| ≤ bar m L d := by
      by_contra u
      rw [fail,ite_eq_right u] at hm
      exact lt_irrefl _ hm
    have res : |value σ .residual d p| ≤ min (radius L d) (1024*L) := hit .residual h₃
    exact ⟨hit .side h₁, hit .width h₂, (le_min_iff.mp res).1,(le_min_iff.mp res).2⟩
  exact Or.inr h

def failures (σ L : ℝ) (ts : List ℝ) : ℕ → Prize
  | 0,_,_ => 0
  | k+1,a,w => failures σ L ts k a w +
    alarm σ L (length (ts.take k)) (observe (slice k a) none w)

theorem failures_ok (σ L : ℝ) (ts : List ℝ) (k : ℕ) (a : Jobs) (w : List Bool) :
    0 ≤ failures σ L ts k a w ∧ ((∀ i < k,
      Calm σ L (length (ts.take i)) (observe (slice i a) none w)) ∨
      1 ≤ failures σ L ts k a w) := by
  induction k with
  | zero => exact ⟨le_rfl, Or.inl (by simp)⟩
  | succ k ih =>
    obtain ⟨u,v⟩ := alarm_ok σ L (length (ts.take k)) (observe (slice k a) none w)
    rw [failures]
    refine ⟨add_nonneg ih.1 u,?_⟩
    rcases ih.2 with h|h
    · rcases v with g|g
      · left
        intro i hi
        rcases Nat.eq_or_lt_of_le (Nat.le_of_lt_succ hi) with rfl|l
        · exact g
        exact h i l
      exact Or.inr (le_add_of_nonneg_of_le ih.1 g)
    exact Or.inr (le_add_of_le_of_nonneg h u)

theorem take_squares (ts : List ℝ) (k : ℕ) : squares (ts.take k) ≤ squares ts := by
  have non : 0 ≤ squares (ts.drop k) := by
    apply List.sum_nonneg
    intro v hv
    obtain ⟨t,_,rfl⟩ := List.mem_map.mp hv
    positivity
  apply (le_add_of_nonneg_right non (a:=squares (ts.take k))).trans_eq
  unfold squares
  rw [←List.sum_append,←List.map_append,List.take_append_drop]

theorem joint_failures (h : Fine σ n ts) (hx : 2≤x) (hl : Real.logb 2 (2+x) ≤ L) (k : ℕ) :
    joint σ ts (failures σ L ts k) ≤ k*(6/x^12) := by
  induction k with
  | zero =>
    rw [Nat.cast_zero,zero_mul]
    exact (joint_const σ ts 0).le
  | succ k ih =>
    have p (m : Axis) := per_test hx hl h.lo h.hi
      (fun t ht => h.legal t (List.mem_of_mem_take ht)) ((take_squares ts k).trans h.small) m
    have q : play σ (ts.take k) none (alarm σ L (length (ts.take k))) ≤ 6/x^12 := by
      change play _ _ _ (fun a => _ + _ + _) ≤ _
      simp only [play_add]
      exact (add_le_add (add_le_add (p .side) (p .width)) (p .residual)).trans_eq (by ring)
    rw [Nat.cast_succ,add_mul,one_mul]
    change joint σ ts (fun a w => failures σ L ts k a w +
      alarm σ L (length (ts.take k)) (observe (slice k a) none w)) ≤ _
    rw [joint_add,joint_slice]
    exact add_le_add ih q

theorem clocks (hn : 2≤n) : (times n).length ≤ n*(2*n) := by
  rw [times,List.length_reverse,Dyadic.times,List.length_map]
  exact (Dyadic.steps _ _).trans (Nat.mul_le_mul_left n (mesh_size n hn).2)

theorem budget (hx : 2≤x) (hn : 2≤n) (nx : (n:ℝ)≤x) :
    (((times n).length+1:ℕ):ℝ)*(6/x^12) ≤ 1/x^5 := by
  have len := Nat.cast_le (α:=ℝ) |>.mpr (clocks hn)
  push_cast at len ⊢
  have nn : 0≤(n:ℝ) := by positivity
  have np : 0<x := by linarith
  have c : ((times n).length:ℝ)+1 ≤ 3*x^2 := by
    nlinarith [sq_le_sq₀ nn np.le |>.mpr nx]
  rw [←mul_div_assoc,div_le_div_iff₀ (by positivity) (by positivity),one_mul]
  have g : 18≤x^5 := (by norm_num : (18:ℝ)≤2^5).trans (pow_le_pow_left₀ (by norm_num) hx _)
  calc
    _ ≤ 18*x^2*x^5 := mul_le_mul_of_nonneg_right (by linarith only [c]) (by positivity)
    _ ≤ x^5*x^2*x^5 := by gcongr
    _ = x^12 := by ring

end
end ThinMatmul.Border.Tail.Toss.Root
