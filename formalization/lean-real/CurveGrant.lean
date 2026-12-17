import CurveInterval

/-! Each run uses one reserve size per omitted leg. Since g_i r ≥ 1/18,
a fixed multiple of g_i suffices even for the cost of just one batch. -/
set_option autoImplicit false
namespace ThinMatmul.Aspect.Splits
open MultiState (Leg)
open ThinMatmul.Dyadic (Pair frac level)
open Population (ell r ell_pos mesh_size)
open SingleRun (mesh loan)
open PackedHistory (Batch)
open Real (sqrt)
noncomputable section
variable {n d s : ℕ} {z : Leg → ℝ} {g : ℝ} {T : Table s n}
  {bands : List ℕ}

def need (n s : ℕ) (i : Fin 3) (l : List Batch) :=
  50*ell n + 2*ell n*s + 1 + 2*l.length + 2*ell n*exchange i l

def cap (n d s : ℕ) (g : ℝ) := 100*d + ⌈g*s*(loan 300000 n:ℝ)⌉₊

def axis (i : Fin 3) : Leg := if i = 0 then .x else if i = 1 then .y else .z

theorem axis_idx (i : Leg) : axis (idx i) = i := by cases i <;> rfl
theorem idx_axis (i : Fin 3) : idx (axis i) = i := by fin_cases i <;> rfl

def principal (n d s : ℕ) (z : Leg → ℝ) : PackedBranch.Dots :=
  fun i => 2^(cap n d s (rate z (axis i)))

theorem rate_floor (hn : 257 ≤ n) (hi : 1/(18*√(n:ℝ)) ≤ g) :
    0 ≤ g ∧ 1 ≤ 18*g*r n := by
  have hp : (0:ℝ) < n := by exact_mod_cast (show 0 < n by omega)
  have e : √(n:ℝ) ≤ r n := Real.sqrt_le_iff.mpr ⟨by positivity,
    by exact_mod_cast (Dyadic.level_bounds (by omega : 2 ≤ n)).1⟩
  have gp : 0 ≤ g := le_trans (by positivity) hi
  exact ⟨gp,by linarith only [(div_le_iff₀ (by positivity)).mp hi,mul_le_mul_of_nonneg_left e gp]⟩

theorem grants (hn : 257 ≤ n) (hi : 1/(18*√(n:ℝ)) ≤ g) (s : ℕ) :
    13000*(ell n:ℝ)*s + 2*(ell n:ℝ)*(s*g*(r n*ell n)) ≤ g*s*(loan 300000 n:ℝ) := by
  obtain ⟨gp,h⟩ := rate_floor hn hi
  have el : (1:ℝ) ≤ ell n := by exact_mod_cast ell_pos n
  have a := mul_le_mul_of_nonneg_right h (show 0 ≤ (ell n:ℝ)*s by positivity)
  have b : (ell n:ℝ) ≤ (ell n:ℝ)^3 := by
    simpa only [pow_one] using pow_le_pow_right₀ el (by decide : 1 ≤ 3)
  have c : (ell n:ℝ)^2 ≤ (ell n:ℝ)^3 := pow_le_pow_right₀ el (by decide : 2 ≤ 3)
  unfold loan
  push_cast
  linarith only [a,mul_le_mul_of_nonneg_left b (show 0 ≤ g*s*r n by positivity),
    mul_le_mul_of_nonneg_left c (show 0 ≤ g*s*r n by positivity),
    show 0 ≤ g*s*r n*(ell n:ℝ)^3 by positivity]

theorem group_len (hn : 257 ≤ n) (T : Table s n) (hb : bands ∈ mesh n) :
    (T.group bands).length ≤ n*(6*r n) := by
  have rp := (mesh_size hn).1
  have len : bands.length ≤ n := by
    have flat := BlockVariance.groups_flat (Nat.mul_pos rp (ell_pos n)) n (level n)
    change (mesh n).flatten = List.range n at flat
    have e := congrArg List.length flat
    rw [List.length_range,List.length_flatten] at e
    apply le_trans _ e.le
    exact List.single_le_sum (fun x _ => Nat.zero_le x) bands.length (List.mem_map.mpr ⟨bands,hb,rfl⟩)
  unfold Table.group
  apply le_trans (SingleRun.flat_bound (p:=6*r n) ?_)
  · rw [List.length_reverse]
    exact Nat.mul_le_mul_right _ len
  intro j _
  rw [Nat.mul_comm 6]
  exact Nat.le_trans (T.lengths _) (Nat.mul_le_mul_right _
    (Nat.pow_le_pow_right (by decide) (Nat.min_le_right _ _)))

theorem reserve (law : Gains.Law axes z) (hn : 257 ≤ n) (hd : n*r n*ell n ≤ d)
    (ok : Balanced z T.choose (pairs n)) (i : Leg)
    (hi : 1/(18*√(n:ℝ)) ≤ rate z i) (hb : bands ∈ mesh n) :
    need n s (idx i) (T.group bands) ≤ cap n d s (rate z i) := by
  have e := Table.loan_score law hn ok i (rate_floor hn hi).1 hb
  have debt := mul_le_mul_of_nonneg_left e (show 0 ≤ 2*(ell n:ℝ) by positivity)
  have large := Nat.le_ceil (rate z i*s*(loan 300000 n:ℝ))
  have len : ((T.group bands).length:ℝ) ≤ n*(6*(r n:ℝ)) := by exact_mod_cast group_len hn T hb
  have pd : 0 < n*r n := Nat.mul_pos (by omega) (mesh_size hn).1
  have money : (n:ℝ)*r n*ell n ≤ d := by exact_mod_cast hd
  have b : (n:ℝ)*r n ≤ d := by exact_mod_cast (Nat.le_mul_of_pos_right _ (ell_pos _)).trans hd
  have l : (ell n:ℝ) ≤ d := by exact_mod_cast (Nat.le_mul_of_pos_left _ pd).trans hd
  have h : (1:ℝ) ≤ ell n := by exact_mod_cast ell_pos n
  apply Nat.cast_le (α:=ℝ) |>.mp
  unfold need cap
  push_cast
  linarith only [h,l,b,money,len,debt,grants hn hi s,large,show 0 ≤ (ell n:ℝ)*s by positivity]

end
end ThinMatmul.Aspect.Splits
