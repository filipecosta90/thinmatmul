import MeshPrice

/-! Enumerating all direction maps and all nine integer reserves.
Every entry is a fixed-width direction index paired with nine integers. -/
set_option autoImplicit false
set_option maxHeartbeats 1100000
set_option maxRecDepth 5000
namespace ThinMatmul.Aspect.Splits.Mesh
open MultiState (Leg)
open ThinMatmul.Dyadic (Pair)
open Population (r ell)
variable {n d : ℕ} {w : Choice} {z : Leg → ℝ} {q : Pair}


def candidates (n d : ℕ) : List (Code n × PriceCode n d) :=
  let ps := prices n d
  (catalog n).flatMap fun j => ps.map (fun p => (j,p))

theorem contains (j : Code n × PriceCode n d) : j ∈ candidates n d := by
  obtain ⟨j,p⟩ := j
  exact List.mem_flatMap.mpr ⟨j,coverage n j,List.mem_map.mpr ⟨p,hit_price p,rfl⟩⟩

theorem candidate_len (n d : ℕ) :
    (candidates n d).length = (catalog n).length * (prices n d).length :=
  flat_len (fun _ => List.length_map _)

theorem candidate_count (hn : n≤d) (hd : n*r n*ell n≤d) :
    (candidates n d).length ≤ 2^(83*d) := by
  rw [candidate_len,show 83*d=2*d+81*d by omega,pow_add]
  exact Nat.mul_le_mul (size hd) (price_small hn)

theorem complete {p : PriceCode n d} (law : Gains.Law axes z) (hn : 2 ≤ n) :
    ∃ j ∈ candidates n d, Balanced z (decoder n j.1) (pairs n) ∧ j.2 = p := by
  obtain ⟨i,_,ok⟩ := exists_balanced law hn
  exact ⟨(i,p),contains _,ok,rfl⟩

end ThinMatmul.Aspect.Splits.Mesh
