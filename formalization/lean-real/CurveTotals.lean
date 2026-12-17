import CurveFee

/-! Sum the local errors over the actual band groups. -/
set_option autoImplicit false
namespace ThinMatmul.Aspect.Splits
open MultiState (Leg)
open SingleRun (mesh moves integers)
open Population (ell r)
open Real (log)
open RealScores (logarithm)
noncomputable section
variable {n d s : ℕ} {T : Table s n} {z : Leg → ℝ}

theorem fees_eq (T : Table s n) (ls : List (List ℕ)) :
    fees T ls =
    2*(moves (ls.map T.group):ℝ) + 20/3*ell n*integers n (ls.map T.group) +
    (8+40*(ell n:ℝ))*moves (ls.map T.group) +
    16*s*cubes (ls.flatMap (Table.part n)) +
    82*ell n*(ls.flatMap (Table.part n)).length + ls.length := by
  induction ls with
  | nil => simp [fees,moves,integers,cubes,Gains.cubes,times,Dyadic.times]
  | cons b ls ih =>
    have add : ∀ l u, cubes (l++u) = cubes l + cubes u :=
      fun _ _ => by simp [cubes,Gains.cubes,times,Dyadic.times]
    rw [show fees T (b::ls) = fee T b + fees T ls by rfl,ih,fee,RunLoans.columnBits,
      List.flatMap_cons,add,List.length_append,List.length_cons]
    simp only [integers,moves,List.flatten_cons,List.map_cons,List.sum_cons,List.length_append]
    push_cast
    ring

theorem fee_bound (T : Table s n) (hn : 257 ≤ n) (hu : d ≤ n^5)
    (hd : n*r n*ell n ≤ d) (hs : s ≤ 2*d) :
    fees T (mesh n).reverse ≤ 1000*(d:ℝ) := by
  obtain ⟨ints,count,_,len⟩ := T.aggregate hn (hs.trans (Nat.mul_le_mul_left _ hu))
  have e : fees T (mesh n).reverse =
      2*(moves T.lists:ℝ) + 20/3*ell n*integers n T.lists +
      (8+40*(ell n:ℝ))*moves T.lists + 16*s*cubes (pairs n) +
      82*ell n*(pairs n).length + T.lists.length := by
    rw [fees,List.map_reverse,List.sum_reverse,← fees,fees_eq,table_flat hn]
    simp only [Table.lists,moves,integers,List.length_flatten,List.map_reverse,
      List.sum_reverse,List.length_map,List.length_reverse]
  rw [e]
  obtain ⟨_,_,length,_,_,cube⟩ := Dyadic.totals logarithm (show 2 ≤ n by omega)
  change (pairs n).length ≤ n*r n at length
  change cubes (pairs n) ≤ 3 at cube
  have hne : 0 < n*r n := Nat.mul_pos (by omega) (Population.mesh_size hn).1
  have est : ell n ≤ d := (Nat.le_mul_of_pos_left _ hne).trans hd
  have nd : n ≤ d := (Nat.le_mul_of_pos_right _ (Population.mesh_size hn).1).trans
    ((Nat.le_mul_of_pos_right _ (Population.ell_pos n)).trans hd)
  have h1 : (integers n T.lists:ℝ)*ell n ≤ 21*d := by exact_mod_cast (by omega : integers n T.lists * ell n ≤ 21*d)
  have h2 : moves T.lists * ell n ≤ 6*d := by
    apply (Nat.mul_le_mul_right _ count).trans
    rw [show n*(6*r n)*ell n = 6*(n*r n*ell n) by ac_rfl]
    exact Nat.mul_le_mul_left _ hd
  have h3 : (moves T.lists:ℝ) ≤ 6*d := by
    exact_mod_cast (Nat.le_mul_of_pos_right _ (Population.ell_pos n)).trans h2
  have h4 : (moves T.lists:ℝ)*ell n ≤ 6*d := by exact_mod_cast h2
  have h5 : ((pairs n).length:ℝ)*ell n ≤ d := by
    exact_mod_cast (Nat.mul_le_mul_right _ length).trans hd
  have h6 : (T.lists.length:ℝ) ≤ 3*d := by exact_mod_cast (by omega : T.lists.length ≤ 3*d)
  have h7 : (s:ℝ) ≤ 2*d := by exact_mod_cast hs
  linarith only [h1,h3,h4,h5,h6,h7,mul_le_mul_of_nonneg_left cube (Nat.cast_nonneg s),
    Nat.cast_nonneg (α:=ℝ) d]

theorem returns_eq (T : Table s n) (i : Leg) (hn : 257 ≤ n) :
    returns T (mesh n).reverse i = 2*score T.choose s i (pairs n) := by
  have e (ls : List (List ℕ)) : returns T ls i = 2*T.due i (ls.flatMap (Table.part n)) := by
    induction ls with
    | nil => simp [returns,Table.due]
    | cons b ls ih =>
      rw [show returns T (b::ls) i = 2*T.due i (Table.part n b)+returns T ls i by rfl,
        ih,← mul_add,List.flatMap_cons]
      simp only [Table.due,List.map_append,List.sum_append]
  have h := T.charge_eq i (ps:=[]) (u:=pairs n) (v:=[]) (by simp)
  rw [List.append_nil,score,zero_add] at h
  rw [returns,List.map_reverse,List.sum_reverse,← returns,e,table_flat hn,h]

theorem earning (ok : Stable z T) (hn : 257 ≤ n) (i : Leg) :
    |returns T (mesh n).reverse i - rate z i*n*s*log 2| ≤ 6214*s+4*n*r n := by
  have v := score_bound ok.law (by omega) ok.balanced s i [] (pairs n) rfl
  have e : duration (pairs n) = (n:ℝ)*log 2 := Dyadic.exact_duration logarithm _ _
  rw [returns_eq T i hn,show rate z i*n*s*log 2 = s*rate z i*duration (pairs n) by rw [e]; ring]
  exact v

end
end ThinMatmul.Aspect.Splits
