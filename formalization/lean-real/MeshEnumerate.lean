import MeshSeek

/-! Enumerate all prices and direction words, charging pair formation,
appending, and copies. A single search in the schedule then suffices to
read any specified direction of a record. -/
set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace ThinMatmul.Aspect.Splits.Mesh
open MultiState (Leg)
open ThinMatmul.Dyadic (Pair)
open Population (r ell)
variable {n d : ℕ}

namespace Generate

def enumerate (n d : ℕ) : List (Code n × PriceCode n d) × ℕ :=
  let directions := series (3^(pairs n).length)
  let nums := series (100*d+2*d*n+1)
  let three := third nums.1
  let nine := third three.1
  let records := grid Prod.mk nine.1 directions.1
  (records.1,directions.2+nums.2+three.2+nine.2+records.2)

theorem enumerate_eq (n d : ℕ) : (enumerate n d).1 = candidates n d := by
  unfold enumerate
  simp only [series_eq,third_eq,grid_eq]
  rfl

theorem enumerate_cost (n d : ℕ) :
    (enumerate n d).2 ≤ 256*(candidates n d).length := by
  unfold enumerate
  simp only [series_eq,third_eq,grid_eq,List.length_finRange,triple_len]
  rw [candidate_len,length,price_length]
  have hp : 0 < 100*d+2*d*n+1 := by omega
  have ht : 0 < 3^(pairs n).length := Nat.pow_pos (by decide)
  generalize 100*d+2*d*n+1 = k at *
  generalize 3^(pairs n).length = t at *
  rw [← pow_mul,← pow_mul,show 3*2=(6:ℕ) by decide,show 3*3=(9:ℕ) by decide]
  have top : 0 < k^9 := Nat.pow_pos hp
  have h₁ := Nat.le_mul_of_pos_left (k^9) ht
  have h₂ := Nat.le_mul_of_pos_right t top
  have a := (le_self_pow₀ hp (by decide : 9 ≠ 0)).trans h₁
  have b := (Nat.pow_le_pow_right hp (by decide : 2≤9)).trans h₁
  have c := (Nat.pow_le_pow_right hp (by decide : 3≤9)).trans h₁
  have e := (Nat.pow_le_pow_right hp (by decide : 6≤9)).trans h₁
  rw [mul_add t 6,show t*(32*k^9) = 32*(t*k^9) by ring]
  omega

def allAxes (k : ℕ) (pool : List Pair) : List Pair → List Leg × ℕ
  | [] => ([],1)
  | a::l =>
    let x := findAxis a pool k
    let y := allAxes k pool l
    (x.1::y.1,x.2+y.2+2)

theorem allAxes_spec (k : ℕ) (pool out : List Pair) :
    (allAxes k pool out).1 = out.map (fun a => read a pool k) ∧
    (allAxes k pool out).2 ≤ 1+out.length*(10*pool.length+3) := by
  induction out with
  | nil => simp [allAxes]
  | cons a l ih =>
    have e := lookup_eq a pool k
    rw [allAxes,List.length_cons,Nat.succ_mul,List.map_cons]
    simp only [ih.1,e.1,true_and]
    omega

def look (n : ℕ) (j : Code n) := allAxes j.val (plan n).1 (plan n).1

theorem look_eq (n : ℕ) (j : Code n) :
    (look n j).1 = (pairs n).map (decoder n j) ∧
    (look n j).2 ≤ 1+(pairs n).length*(10*(pairs n).length+3) := by
  rw [look,plan_eq]
  exact allAxes_spec _ _ _

end Generate

end ThinMatmul.Aspect.Splits.Mesh
