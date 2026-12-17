import ThinMatmul.SingleRunGroup

/-! Counting the digits in one dyadic interval. The elementary bound
bin(s,k) ≤ s^k avoids a uniform entropy estimate for small batches. -/
namespace ThinMatmul.SingleRun
open Population (ell r ell_pos mesh_size)
open ThinMatmul.Dyadic (level band stride)
open PackedHistory (Batch bin bin_le width width_spec)
variable {n d M s k j : Nat} {b : Batch} {l : List Batch}

theorem bin_power (s k : Nat) : bin s k ≤ s^k := by
  induction s generalizing k with
  | zero => cases k <;> simp [bin]
  | succ s ih =>
    cases k with
    | zero => simp [bin]
    | succ k =>
      rw [bin]
      apply Nat.le_trans (Nat.add_le_add (ih k) (ih (k+1)))
      rw [Nat.pow_succ,Nat.pow_succ,Nat.add_comm,← Nat.mul_succ]
      exact Nat.mul_le_mul_right _ (Nat.pow_le_pow_left (Nat.le_succ _) _)

theorem alphabet (n : Nat) : 2*n^5 ≤ radix n-2 ∧ 2^(ell n) ≤ radix n-2 := by
  have h := ell_pos n
  have e : 2*(2*n^5) ≤ radix n := by
    calc
      _ ≤ 2*(2*(2^ell n)^5) := Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _
        (Nat.pow_le_pow_left (Population.ell_lower n) _))
      _ = 2^(ell n*5+2) := by rw [← Nat.pow_mul,← Nat.pow_succ',← Nat.pow_succ']
      _ ≤ _ := Nat.pow_le_pow_right (by decide) (by omega)
  have f : 2*2^ell n ≤ radix n := by
    rw [← Nat.pow_succ']
    exact Nat.pow_le_pow_right (by decide) (by omega)
  have := (radix_size n).1
  omega

theorem width_exchange (h : b.s ≤ 2*n^5) : width (radix n) b ≤ b.k := by
  apply Nat.le_of_not_gt
  intro lt
  have enough : b.M ≤ (radix n-2)^b.k :=
    Nat.le_trans (bin_power b.s b.k) (Nat.pow_le_pow_left (Nat.le_trans h (alphabet n).1) _)
  exact Nat.not_le_of_gt ((width_spec (radix_size n).1 b).2.2 _ lt) enough

theorem width_final (n : Nat) (b : Batch) : width (radix n) b * ell n ≤ b.s + ell n := by
  generalize hj : width (radix n) b = j
  cases j with
  | zero => simp
  | succ j =>
    have h := (width_spec (radix_size n).1 b).2.2 j (by omega)
    have bound := Nat.lt_of_le_of_lt (Nat.pow_le_pow_left (alphabet n).2 j)
      (Nat.lt_of_lt_of_le h (bin_le b.s b.k))
    rw [← Nat.pow_mul,Nat.mul_comm (ell n)] at bound
    rw [Nat.succ_mul]
    exact Nat.add_le_add_right (Nat.le_of_not_gt (fun lt =>
      (Nat.not_le_of_gt bound) (Nat.pow_le_pow_right (by decide) (Nat.le_of_lt lt)))) _

/-- Each move has at most one batch per current output. -/
structure Trace (s n M : Nat) where
  plan : PackedPool.Plan
  data : Schedule s n M plan
  few : ∀ q, q.Valid → ∀ i, (plan q i).length ≤ 3

namespace Trace

def pair (a : Trace s n M) (q : ThinMatmul.Dyadic.Pair) := a.plan q false ++ a.plan q true

def bandPairs (n j : Nat) :=
  let v := ThinMatmul.Dyadic.visits j (level n)
  band v (stride j (level n)) v

def interval (a : Trace s n M) (j : Nat) := ((bandPairs n j).reverse).flatMap a.pair

def group (a : Trace s n M) (u : List Nat) := u.reverse.flatMap a.interval

theorem band_mem {q : ThinMatmul.Dyadic.Pair} (h : q ∈ bandPairs n j) :
    q.Valid ∧ ThinMatmul.Dyadic.visits j (level n) ≤ q.u := by
  obtain ⟨lo,_,eq⟩ := ThinMatmul.Dyadic.band_range h
  have := ThinMatmul.Dyadic.visits_pos j (level n)
  exact ⟨⟨by omega,eq.symm ▸ ThinMatmul.Dyadic.stride_pos j (level n)⟩,Nat.le_of_lt lo⟩

theorem pair_length (a : Trace s n M) {q : ThinMatmul.Dyadic.Pair} (hq : q.Valid) :
    (a.pair q).length ≤ 6 := by
  rw [pair,List.length_append]
  exact Nat.add_le_add (a.few q hq false) (a.few q hq true)

theorem interval_width (a : Trace s n M) (hn : 4 ≤ n) (hm : M^2 ≤ n)
    (hs : s ≤ 2*n^5) (h : b ∈ a.interval j) :
    b.s ≤ s ∧ width (radix n) b * ThinMatmul.Dyadic.visits j (level n) ≤ s := by
  obtain ⟨q,hq,h⟩ := List.mem_flatMap.mp h
  obtain ⟨hv,lo⟩ := band_mem (List.mem_reverse.mp hq)
  have e : ∃ i, b ∈ a.plan q i := by
    rcases List.mem_append.mp h with h|h
    · exact ⟨false,h⟩
    · exact ⟨true,h⟩
  obtain ⟨i,h⟩ := e
  have bound := active_bound (a.data.policy q i) b h
  have rate : q.u*b.k ≤ b.s := by
    obtain ⟨l,r⟩ := PackedPool.rounded_rate hv.1 (PackedPool.freq_bound hn hm)
      (by omega) b.s
    rw [a.data.rounded q hv i b h]
    split <;> assumption
  refine ⟨bound,Nat.le_trans ?_ (Nat.le_trans rate bound)⟩
  rw [Nat.mul_comm]
  exact Nat.mul_le_mul lo (width_exchange (Nat.le_trans bound hs))

end Trace
end ThinMatmul.SingleRun
