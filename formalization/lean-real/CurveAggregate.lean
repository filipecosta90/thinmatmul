import CurveReturns

/-! Summing the two modal errors at every move. -/
set_option autoImplicit false
namespace ThinMatmul.Aspect.Splits
open MultiState (Leg)
open ThinMatmul.Dyadic (Pair frac)
open Population (ell)
open PackedHistory (Batch)
noncomputable section
variable {n s : ℕ} {T : Table s n} {q : Pair} {u : List Pair}

def balance (i : Fin 3) (l : List Tag) := (l.map (earned i)).sum

theorem pair_error (T : Table s n) (i : Leg) (h : q.Valid) (hs : s ≤ 2*n^5) :
    |balance (idx i) (T.tag q) - 2*T.charge i q| ≤
      16*s*(frac ℝ q)^3 + 82*ell n := by
  have local_error (b : Batch) (hb : b ∈ T.pair q) :
      |earned (idx i) (b,q.u-1,2*q.h) -
        2*frac ℝ q*((if b.held = idx i then b.s else 0:ℕ):ℝ)| ≤
          8*s*(frac ℝ q)^3+41*ell n := by
    unfold earned
    split
    · obtain ⟨e,k⟩ := T.bound hb
      exact (batch_error h (e.trans hs) k).trans (by
        gcongr; unfold frac; positivity)
    · simp only [Nat.cast_zero,mul_zero,sub_zero,abs_zero]
      unfold frac
      positivity
  let b := action q (T.choose q)
  let c := localize (T.choose q) (T.atMove q)
  have a := local_error (b.Y c) List.mem_cons_self
  have e := local_error (b.Z c) (List.mem_cons_of_mem _ List.mem_cons_self)
  rw [Table.charge,← load_eq q]
  change |balance (idx i) ([(b.Y c,q.u-1,2*q.h),(b.Z c,q.u-1,2*q.h)]) -
    2*(frac ℝ q*((( [b.Y c,b.Z c].map (fun p => if p.held = idx i then p.s else 0)).sum:ℕ):ℝ))| ≤ _
  simp only [balance,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,
    Nat.cast_add,add_zero,abs_le]
  constructor <;> linarith only [abs_le.mp a,abs_le.mp e]

theorem group_error (T : Table s n) (i : Leg) (h : ∀ q ∈ u, q.Valid) (hs : s ≤ 2*n^5) :
    |balance (idx i) (T.line u) - 2*T.due i u| ≤
      16*s*cubes u + 82*ell n*u.length := by
  induction u with
  | nil => simp [balance,Table.line,Table.due,cubes,times,Gains.cubes,Dyadic.times]
  | cons q u ih =>
    have a := abs_le.mp (ih (fun _ e => h _ (List.mem_cons_of_mem _ e)))
    have b := abs_le.mp (pair_error T i (h _ List.mem_cons_self) hs)
    rw [show cubes (q::u) = frac ℝ q ^3 + cubes u by rfl]
    simp only [balance,Table.line,List.reverse_cons,List.flatMap_append,List.flatMap_singleton,
      List.map_append,List.sum_append,Table.due,List.map_cons,List.sum_cons,List.length_cons,
      Nat.cast_succ,abs_le] at a b ⊢
    constructor <;> linarith only [a.1,a.2,b.1,b.2]

end
end ThinMatmul.Aspect.Splits
