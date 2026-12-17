import MeshTokens
import Mathlib.Data.List.ProdSigma

/-! Every bounded record list occurs. Each additional record multiplies
the enumeration bound by at most (M+2)^8. -/
set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace ThinMatmul.Aspect.Mesh
variable {M n : ℕ} {l : List Token}

def tokens (M : ℕ) : List Token :=
  let t := List.range (M+1)
  let axes := t ×ˢ (t ×ˢ t)
  (t ×ˢ (axes ×ˢ axes)).map fun ⟨tag,(a,b,c),(i,j,k)⟩ =>
    ⟨tag,a,b,c,i,j,k⟩

theorem tokens_exact {u : Token} : u ∈ tokens M ↔ u.Small M := by
  obtain ⟨tag,a,b,c,i,j,k⟩ := u
  simp only [tokens,List.mem_map]
  constructor
  · rintro ⟨⟨tag',⟨a',b',c'⟩,⟨i',j',k'⟩⟩,h,e⟩
    cases e
    simpa only [List.mem_product,List.mem_range,Nat.lt_succ_iff,Token.Small,and_assoc] using h
  · intro h
    refine ⟨⟨tag,(a,b,c),(i,j,k)⟩,?_,rfl⟩
    simpa only [List.mem_product,List.mem_range,Nat.lt_succ_iff,Token.Small,and_assoc] using h

theorem tokens_length (M : ℕ) : (tokens M).length = (M+1)^7 := by
  simp only [tokens,List.length_map,List.length_product,List.length_range]
  ring

def wordsUpTo (M : ℕ) : ℕ → List (List Token)
  | 0 => [[]]
  | n+1 => [] :: (tokens M ×ˢ wordsUpTo M n).map (fun p => p.1::p.2)

theorem words_exact : l ∈ wordsUpTo M n ↔ l.length ≤ n ∧ ∀ u ∈ l, u.Small M := by
  induction n generalizing l with
  | zero => cases l <;> simp [wordsUpTo]
  | succ n ih =>
    cases l with
    | nil => simp [wordsUpTo]
    | cons x l =>
      simp [wordsUpTo,tokens_exact,ih,and_assoc,and_left_comm,and_comm]

theorem words_bound (M n : ℕ) : (wordsUpTo M n).length ≤ (M+2)^(8*n) := by
  induction n with
  | zero => simp [wordsUpTo]
  | succ n ih =>
    rw [wordsUpTo,List.length_cons,List.length_map,List.length_product,tokens_length,
      Nat.mul_succ,pow_add,mul_comm ((M+2)^(8*n))]
    have t : 1 ≤ (M+2)^(8*n) := Nat.pow_pos (by omega)
    have k : (M+1)^7+1 ≤ (M+2)^8 := by
      have e := Nat.pow_le_pow_left (show M+1≤M+2 by omega) 7
      rw [pow_succ _ 7]
      have b : 1 ≤ (M+2)^7 := Nat.pow_pos (by omega)
      nlinarith
    calc
      _ ≤ (M+1)^7*(M+2)^(8*n)+(M+2)^(8*n) :=
        Nat.add_le_add (Nat.mul_le_mul_left _ ih) t
      _ = ((M+1)^7+1)*(M+2)^(8*n) := (Nat.succ_mul _ _).symm
      _ ≤ _ := Nat.mul_le_mul_right _ k

def records (M : ℕ) := wordsUpTo M 11

theorem records_exact : l ∈ records M ↔ l.length ≤ 11 ∧ ∀ u ∈ l, u.Small M :=
  words_exact

theorem records_bound (M : ℕ) : (records M).length ≤ (M+2)^90 :=
  (words_bound M 11).trans (Nat.pow_le_pow_right (by omega) (by decide))

end ThinMatmul.Aspect.Mesh
