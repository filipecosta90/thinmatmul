import TiltBill

/-! Read counts of the side held by a batch. Summing the costs for
the two long sides recovers the exact KL charge on X. -/

set_option autoImplicit false

namespace ThinMatmul.ZeroTilt
open PackedHistory (Batch)
open SingleRun (Trace mesh)
open ThinMatmul.Dyadic (Pair frac level)
open Population (ell r)
noncomputable section

variable {s n M : ℕ}


theorem read_cons (j : Fin 3) (b : Batch) (bs : List Batch) :
    SharpGains.reads (tagAxis j (b::bs)) =
      (if b.held = j then b.s else 0) + SharpGains.reads (tagAxis j bs) := by
  by_cases h : b.held = j <;> simp [SharpGains.reads,tagAxis,h]

private theorem read_parts (l : List Batch) :
    SharpGains.reads (tagAxis 1 l) + SharpGains.reads (tagAxis 2 l) =
      SharpGains.reads l := by
  induction l with
  | nil => rfl
  | cons b l ih =>
    rw [read_cons,read_cons,add_add_add_comm,ih]
    have h : b.held = 0 ∨ b.held = 1 ∨ b.held = 2 := by omega
    rcases h with h|h|h <;> simp [h,SharpGains.reads]

theorem sum_bill (T : Trace s n M) (j : Fin 3) (hn : 257 ≤ n) :
    ((mesh n).reverse.map (tiltBill T j)).sum =
      SharpGains.total (M/(n:ℝ)) (forAxis T j) (Dyadic.schedule (level n) n) := by
  let f := SharpGains.charge (M/(n:ℝ)) (forAxis T j)
  have h (l : List (List ℕ)) :
      (l.map (tiltBill T j)).sum = ((l.flatMap (pairs n)).map f).sum := by
    induction l with
    | nil => simp
    | cons u l ih =>
      rw [List.map_cons,List.sum_cons,List.flatMap_cons,List.map_append,List.sum_append,ih]
      rfl
  rw [h,merge_pairs,mesh,
    BlockVariance.groups_flat (Nat.mul_pos (Population.mesh_size hn).1 (Population.ell_pos _)),
    List.range_eq_range']
  change ((ReaderPolicy.DyadicBlock.itinerary (level n) 0 n).map f).sum = _
  rw [SharpGains.itinerary_eq,List.map_reverse,List.sum_reverse]
  rfl

theorem tilt_X (T : Trace s n M) (hn : 257 ≤ n) :
    ((mesh n).reverse.map (tiltBill T 1)).sum + ((mesh n).reverse.map (tiltBill T 2)).sum =
      SharpGains.total (M/(n:ℝ)) T.plan (Dyadic.schedule (level n) n) := by
  rw [sum_bill T 1 hn,sum_bill T 2 hn]
  generalize Dyadic.schedule (level n) n = l
  unfold SharpGains.total
  induction l with
  | nil => simp
  | cons q l ih =>
    have h : SharpGains.charge (M/(n:ℝ)) (forAxis T 1) q +
        SharpGains.charge (M/(n:ℝ)) (forAxis T 2) q =
        SharpGains.charge (M/(n:ℝ)) T.plan q := by
      rw [SharpGains.charge,SharpGains.charge,SharpGains.charge,add_add_add_comm,← add_mul,
        ← add_mul,← Nat.cast_add,← Nat.cast_add,forAxis,forAxis,read_parts,forAxis,forAxis,read_parts]
    rw [List.map_cons,List.sum_cons,List.map_cons,List.sum_cons,List.map_cons,List.sum_cons,
      add_add_add_comm,h,ih]

private theorem read_bound (T : Trace s n M) (j : Fin 3) (q : Pair) (hq : q.Valid) (i : Bool) :
    SharpGains.reads (forAxis T j q i) ≤ s := by
  have a := SingleRun.play_limit _ _ (T.data.distinct q hq i)
  rw [(PackedPool.play_stats ..).1] at a
  refine Nat.le_trans ?_ a
  unfold forAxis
  generalize T.plan q i = l
  induction l with
  | nil => exact Nat.le_refl 0
  | cons b l ih =>
    rw [read_cons,List.map_cons,List.sum_cons]
    exact Nat.add_le_add (by split <;> omega) ih

theorem tilt_nonneg (T : Trace s n M) (j : Fin 3) (bands : List ℕ)
    (hn : 257 ≤ n) (hm : M^2 ≤ n) : 0 ≤ tiltBill T j bands :=
  SharpGains.total_nonneg (TiltGains.narrow hn hm).1 (TiltGains.narrow hn hm).2
    _ _ (fun _ h => valid h)

theorem tilt_le (T : Trace s n M) (j : Fin 3) (hn : 257 ≤ n) (hm : M^2 ≤ n) :
    ((mesh n).reverse.map (tiltBill T j)).sum ≤ 10*(s:ℝ) := by
  rw [sum_bill T j hn]
  have ok : SharpGains.within (2*s) (forAxis T j) := by
    intro q hq
    refine Nat.le_trans (Nat.mul_le_mul_left q.u ?_) (Nat.le_add_right _ _)
    have := read_bound T j q hq false
    have := read_bound T j q hq true
    omega
  refine (SharpGains.mesh_loss hn hm _ ok).trans ?_
  have h : 0 < (n:ℝ) := by exact_mod_cast (show 0 < n by omega)
  have small : (M:ℝ)^2 ≤ n := by exact_mod_cast hm
  have small' : (M:ℝ)/n ≤ 1/16 := (TiltGains.narrow hn hm).2
  rw [div_le_iff₀ h] at small'
  have lg : Real.log 2 ≤ 1 := by linarith [Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ)<2)]
  have e : (M:ℝ)^2*Real.log 2 + 9*M ≤ 5*n := by
    linarith [mul_le_mul_of_nonneg_left lg (sq_nonneg (M:ℝ))]
  refine (mul_le_mul_of_nonneg_left e (by positivity)).trans ?_
  push_cast
  rw [div_mul_eq_mul_div,div_le_iff₀ h]
  exact le_of_eq (by ring)

end
end ThinMatmul.ZeroTilt
