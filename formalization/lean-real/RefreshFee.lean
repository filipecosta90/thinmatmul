import RefreshCoarse
set_option autoImplicit false
set_option maxHeartbeats 750000
set_option maxRecDepth 5600
namespace ThinMatmul.Border.Refresh
open Real
noncomputable section
variable {m n k a b c i j : ℕ} {p q x y z : ℝ}
variable {s t w : List (Fin 3)} {l r : List ℕ}
variable {Z : Fin 3 → ℝ} {o : Fin 3} {ts us : List ℝ} {w₀ : Path}
variable {B : List (List ℝ)} {u : List Flag} {L : List ℝ}

def markFee (k : ℕ) := unitTime k*(1-unitTime k)

theorem encode_price (k : ℕ) (Z : Fin 3 → ℝ)
    (len : l.length=s.length) (pos : ∀ i ∈ l, 0 < i) :
    priceList k Z (encode s l) =
      wordProb Z s*(markFee k)^s.length*(price k Z none)^(l.sum-s.length) := by
  induction s generalizing l with
  | nil => simp at len;subst l;simp [encode,priceList,wordProb]
  | cons i s ih =>
    cases l with
    | nil => simp at len
    | cons a l =>
      have ap := pos a (by simp)
      have good : ∀ i ∈ l, 0 < i := fun i p => pos i (by simp [p])
      have f : l.length = s.length := Nat.succ.inj len
      have e := ih f good
      have ls : l.length ≤ l.sum := by
        clear e f len pos
        induction l with
        | nil => simp
        | cons i w hw =>
          have v := hw (fun j p => good j (by simp [p]))
          have p := good i (by simp)
          rw [List.length_cons,List.sum_cons]
          omega
      have m : priceList k Z (encode (i::s) (a::l)) =
          Z i*markFee k*((price k Z none)^(a-1)*priceList k Z (encode s l)) := by
        simp [encode,priceList,price,markFee]
      rw [m,e,wordProb,wordProb,List.map_cons,List.prod_cons,List.length_cons,List.sum_cons,
        show a+l.sum-(s.length+1) = a-1+(l.sum-s.length) by omega,pow_add,pow_succ]
      ring

theorem encode_row (Z : Fin 3 → ℝ) (h : l ∈ boxes k s) :
    priceList k Z (encode s l) =
      wordProb Z s*fee k s.length*((1-unitTime k)^s.length*
        (1-2*unitTime k^2)^((k-1)*s.length)) := by
  obtain ⟨len,sum,pos⟩ := row_iff.mp (Finset.mem_filter.mp h).1
  rw [encode_price _ _ len pos,sum,show k*s.length-s.length = (k-1)*s.length by
    rw [Nat.sub_mul,one_mul],price,markFee,fee,mul_pow,mul_pow]
  unfold unitTime
  ring

theorem bernoulli (up : x ≤ 1) (n : ℕ) :
    1-n*x ≤ (1-x)^n := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ,Nat.cast_succ]
    linarith [mul_le_mul_of_nonneg_right ih (sub_nonneg.mpr up),
      mul_nonneg (Nat.cast_nonneg (α:=ℝ) n) (sq_nonneg x)]

end
end ThinMatmul.Border.Refresh
