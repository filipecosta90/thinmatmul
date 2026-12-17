import ThinMatmul.Sampler

/-!
Integer binomial estimates for the degree-16 graph in Lemma A.2.
We bound e by 30/11 without real numbers, via
(1 + 1/n)^n ≤ (256/255)^256 ≤ 30/11.
-/
namespace ThinMatmul.Sampler

set_option exponentiation.threshold 1024
set_option maxRecDepth 2048

/-- Bernoulli for the factor x/(x+1). -/
theorem bernoulli_neg (x m : Nat) :
    (x+1)*(x+1)^m ≤ m*(x+1)^m + (x+1)*x^m := by
  induction m with
  | zero => simp
  | succ m ih =>
    have h := Nat.mul_le_mul_right (x+1) ih
    rw [Nat.pow_succ, Nat.pow_succ, ← Nat.mul_assoc (x+1) ((x+1)^m)]
    refine Nat.le_trans h ?_
    have hx := Nat.mul_le_mul_left (x+1) (Nat.pow_le_pow_left (Nat.le_succ x) m)
    grind

theorem unit_growth (n : Nat) (pn : 0 < n) : 11*(n+1)^n ≤ 30*n^n := by
  let x := 256*n - 1
  have hx : x+1 = 256*n := by unfold x; omega
  have px : 0 < x := by omega
  have one : (n+1) * x^256 ≤ n * (x+1)^256 := by
    apply Nat.le_of_mul_le_mul_left _ px
    calc
      x * ((n+1) * x^256) = (x*(n+1)) * x^256 := by ac_rfl
      _ ≤ ((x + 256*1)*n) * x^256 := Nat.mul_le_mul_right _ (by grind)
      _ = n * ((x + 256*1)*x^256) := by ac_rfl
      _ ≤ n * (x * (x+1)^256) := Nat.mul_le_mul_left _ (bernoulli x 1 256)
      _ = _ := Nat.mul_left_comm _ _ _
  have two : 255 * (x+1)^n ≤ 256 * x^n := by
    have b := bernoulli_neg x n
    apply Nat.le_of_mul_le_mul_left _ pn
    rw [hx] at *
    grind
  have a := Nat.pow_le_pow_left one n
  rw [Nat.mul_pow, Nat.mul_pow, Nat.pow_right_comm x, Nat.pow_right_comm (x+1)] at a
  have b := Nat.pow_le_pow_left two 256
  rw [Nat.mul_pow, Nat.mul_pow] at b
  have h : 11 * ((x+1)^n)^256 ≤ 30 * (x^n)^256 := by
    apply Nat.le_of_mul_le_mul_left _ (Nat.pow_pos (n:=256) (by decide : 0 < 255))
    calc
      _ = 11 * (255^256 * ((x+1)^n)^256) := Nat.mul_left_comm _ _ _
      _ ≤ 11 * (256^256 * (x^n)^256) := Nat.mul_le_mul_left _ b
      _ ≤ 255^256 * (30 * (x^n)^256) := by
        rw [← Nat.mul_assoc, ← Nat.mul_assoc]
        exact Nat.mul_le_mul_right _ (by decide)
  apply Nat.le_of_mul_le_mul_right _ (Nat.pow_pos (n:=256) (Nat.pow_pos (n:=n) px))
  calc
    _ = 11 * ((n+1)^n * (x^n)^256) := Nat.mul_assoc _ _ _
    _ ≤ 11 * (n^n * ((x+1)^n)^256) := Nat.mul_le_mul_left _ a
    _ = n^n * (11 * ((x+1)^n)^256) := Nat.mul_left_comm _ _ _
    _ ≤ n^n * (30 * (x^n)^256) := Nat.mul_le_mul_left _ h
    _ = _ := by rw [Nat.mul_left_comm, Nat.mul_assoc]

theorem growth (n s : Nat) (pn : 0 < n) : 11^s * (n+s)^n ≤ 30^s * n^n := by
  have a := Nat.pow_le_pow_left (bernoulli n 1 s) n
  rw [Nat.mul_one, Nat.mul_pow, Nat.mul_pow, Nat.pow_right_comm n s,
      Nat.pow_right_comm (n+1) s] at a
  have h := Nat.pow_le_pow_left (unit_growth n pn) s
  rw [Nat.mul_pow, Nat.mul_pow] at h
  apply Nat.le_of_mul_le_mul_right _ (Nat.pow_pos (n:=s) (Nat.pow_pos (n:=n) pn))
  calc
    _ = 11^s * ((n+s)^n * (n^n)^s) := by ac_rfl
    _ ≤ 11^s * (n^n * ((n+1)^n)^s) := Nat.mul_le_mul_left _ a
    _ = n^n * (11^s * ((n+1)^n)^s) := by ac_rfl
    _ ≤ n^n * (30^s * (n^n)^s) := Nat.mul_le_mul_left _ h
    _ = _ := by ac_rfl

variable {α : Type}

theorem masses_mul (l : List α) (f : α → Nat) (c : Nat) :
    (l.map (fun x => f x * c)).sum = (l.map f).sum * c := by
  induction l <;> simp [*, Nat.add_mul]

theorem subset_mass (l : List α) (u v : Nat) :
    ((subsets l).map fun s => u^(l.length-s.length)*v^s.length).sum = (u+v)^l.length := by
  induction l with
  | nil => simp [subsets]
  | cons x l ih =>
    rw [subsets,List.map_append,List.sum_append_nat,List.map_map,List.length_cons,
        Nat.pow_succ,Nat.mul_add,←ih]
    congr 1
    · rw [← masses_mul]
      congr 1
      apply List.map_congr_left
      intro s hs
      have le := (subsets_spec.mp hs).length_le
      rw [show l.length + 1 - s.length = (l.length - s.length)+1 by omega, Nat.pow_succ]
      ac_rfl
    · rw [← masses_mul]
      congr 1
      apply List.map_congr_left
      intro s hs
      simp only [Function.comp_apply, List.length_cons, Nat.add_sub_add_right, Nat.pow_succ]
      ac_rfl

theorem filter_sum (l : List α) (f : α → Nat) (p : α → Bool) :
    ((l.filter p).map f).sum ≤ (l.map f).sum := by
  induction l with
  | nil => simp
  | cons a l ih =>
    rw [List.filter_cons, List.map_cons, List.sum_cons]
    split
    · rw [List.map_cons, List.sum_cons]; omega
    · omega

/-- Binomial(n,s)·(11s)^s ≤ (30n)^s, including the endpoint s=n. -/
theorem sets_bound (l : List α) (s : Nat) (hn : 0 < l.length) (hs : s ≤ l.length) :
    (sets l s).length * (11*s)^s ≤ (30*l.length)^s := by
  let w := fun u : List α => l.length^(l.length-u.length)*s^u.length
  have h : ((sets l s).map w).sum ≤ (l.length+s)^l.length := by
    rw [← subset_mass]
    exact filter_sum (subsets l) w _
  have rw' : ∀ u ∈ sets l s, w u = l.length^(l.length-s)*s^s := by
    intro u hu
    simp only [w, (sets_spec.mp hu).2]
  rw [List.map_congr_left rw', List.map_const', List.sum_replicate_nat] at h
  have g := growth l.length s hn
  apply Nat.le_of_mul_le_mul_right _ (Nat.pow_pos (n:=l.length-s) hn)
  rw [Nat.mul_pow, Nat.mul_pow]
  calc
    _ = 11^s * ((sets l s).length * (l.length^(l.length-s) * s^s)) := by ac_rfl
    _ ≤ 11^s * (l.length+s)^l.length := Nat.mul_le_mul_left _ h
    _ ≤ 30^s * l.length^l.length := g
    _ = _ := by rw [Nat.mul_assoc, ← Nat.pow_add, Nat.add_sub_of_le hs]

end ThinMatmul.Sampler
