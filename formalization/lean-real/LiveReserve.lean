import ZeroTiltLayout
import ThinMatmul.BlockVarianceIntervals

/-! The thirty-bit scale is unnecessary for the physical reader.
At every cut of an actual chain, the 29B-bit reservation retains
at least 28B bits on each dot. Count exchanges and floors only on
the processed prefix. -/
namespace ThinMatmul.LiveCap
open Population (ell r ell_lower level_ell)
open ThinMatmul.Dyadic (level)
open SingleRun (Trace mesh)
open PackedBranch (Job Shapes Dots Layouts Pools finalDots loan pools)
open PackedFourier (Ticket)
open BlockVariance (Move blockMoves tuples parts)
noncomputable section

variable {n s : ℕ} {bands pre rest : List ℕ}
  {before after : List (List Job)} {jobs : List Job} {t : Ticket}

def scale (s n : ℕ) := s * r n * ell n ^ 3

theorem large (hn : 513 ≤ n) :
    10 ≤ ell n ∧ 32 ≤ r n ∧ 2*level n ≤ ell n+1 := by
  have he : 10 ≤ ell n := by
    by_contra h
    have := (ell_lower n).trans (Nat.pow_le_pow_right (by decide) (show ell n ≤ 9 by omega))
    omega
  have l := (level_ell n).2
  exact ⟨he,Nat.pow_le_pow_right (by decide : 0 < 2) (show 5 ≤ level n by omega),
    by unfold level ell; omega⟩

theorem scale_lower (hn : 513 ≤ n) (hs : 0 < s) :
    3200 * ell n ≤ scale s n := by
  obtain ⟨he,hr,_⟩ := large hn
  have h := Nat.mul_le_mul (Nat.mul_le_mul hs hr) (Nat.pow_le_pow_left he 2)
  rw [scale,pow_succ (ell n) 2,← Nat.mul_assoc]
  exact Nat.mul_le_mul_right _ h

theorem price (hn : 513 ≤ n) (hs : 0 < s) {xs : List PackedPool.History}
    (ex : (xs.map PackedPool.exchanges).sum ≤ 4*s*(r n*ell n))
    (count : xs.length ≤ r n*ell n + ell n^2) :
    PackedPool.cost (level n+2) xs ≤ scale s n := by
  obtain ⟨he,hr,hl⟩ := large hn
  have h₁ := Nat.mul_le_mul (show level n+2 ≤ ell n by omega) ex
  have h₂ : xs.length ≤ 2*(s*r n*ell n^2) := by
    have a := Nat.mul_le_mul (Nat.le_mul_of_pos_left (r n) hs)
      (Nat.le_self_pow (by decide : 2 ≠ 0) (ell n))
    have b := Nat.le_mul_of_pos_left (ell n^2) (Nat.mul_pos hs (show 0 < r n by omega))
    omega
  rw [PackedPool.cost_eq]
  calc
    _ ≤ ell n * (4*s*(r n*ell n)) + 2 * (2*(s*r n*ell n^2)) :=
      Nat.add_le_add h₁ (Nat.mul_le_mul_left _ h₂)
    _ = s*r n*ell n^2 * 8 := by ring
    _ ≤ scale s n := by
      rw [scale,pow_succ (ell n) 2,← Nat.mul_assoc]
      exact Nat.mul_le_mul_left _ (by omega)

theorem prefix_bound {w : PackedPool.Moves} (hn : 513 ≤ n) (hs : 0 < s)
    (ok : PackedPool.Trace s w) (group : bands ∈ mesh n)
    {before after : List (List ℕ)}
    (cut : (parts (ell n ^ 2) bands).reverse = before ++ after) :
    2^(28 * scale s n) ≤ PackedPool.run (n^50) (2^(29 * scale s n))
        (before.map (PackedPool.blockHistory w (level n))) := by
  let xs := before.map (PackedPool.blockHistory w (level n))
  let ys := after.map (PackedPool.blockHistory w (level n))
  have eq : (xs++ys).Perm (PackedPool.groupHistory w (level n) (ell n) bands) := by
    rw [PackedPool.groupHistory,← List.map_append,← cut]
    exact (List.reverse_perm _).map _
  obtain ⟨small,ex,count⟩ := PackedPool.group_stats ok (level_ell n).1
    (Population.ell_pos n) group
  rw [← eq.length_eq,List.length_append] at count
  rw [← (eq.map PackedPool.exchanges).sum_eq,List.map_append,List.sum_append] at ex
  have hx := price (xs:=xs) hn hs ((Nat.le_add_right _ _).trans ex)
    ((Nat.le_add_right _ _).trans count)
  have e : n^50 < 2^(16*scale s n) := by
    apply lt_of_le_of_lt (Nat.pow_le_pow_left (ell_lower n) _)
    rw [← pow_mul]
    have := scale_lower hn hs
    have := Population.ell_pos n
    exact Nat.pow_lt_pow_right (by decide) (by omega)
  have per : ∀ x ∈ xs, PackedPool.Valid x ∧ PackedPool.Small (level n+2) x ∧
      (level n+2)*x.length ≤ 12*scale s n :=
    fun x h => small x (eq.mem_iff.mp (List.mem_append_left _ h))
  have start : 2^(16*scale s n + 12*scale s n + PackedPool.cost (level n+2) xs) ≤
      2^(29*scale s n) := Nat.pow_le_pow_right (by decide) (by omega)
  rw [show 28*scale s n = 16*scale s n + 12*scale s n by omega]
  exact (PackedPool.reserve ((show 3 ≤ 3^50 by decide).trans
    (Nat.pow_le_pow_left (show 3 ≤ n by omega) _)) e per start).2

end
end ThinMatmul.LiveCap
