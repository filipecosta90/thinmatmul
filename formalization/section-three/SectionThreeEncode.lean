import SectionThreePower
import ScanReadback
import ThinMatmul.GroupedRectBankMany

/-! Encode one packet per batch and input word. Padded inputs use the
zero already present in the bank. -/
set_option autoImplicit false
namespace ThinMatmul.SectionThree
open SharedScan GroupedRect PacketRecovery

theorem encode {I K : Type} [Field K] {d B : ℕ} {γ : ℝ} (pack : Pack d (γ/1)) (m : ℕ)
    (A : Bank K I) (X : (I → K) → Fin B → Word d m → K)
    (ins : ∀ n z, A.Has (fun x => X x n z)) :
    A.Builds (2*(batchCount B pack.w * (pack.E.cost * m^d)))
      (fun C => ∀ q u z, C.Has fun x => encoded pack (X x) q u z) := by
  classical
  let J := Fin (batchCount B pack.w) × Word d m
  let l := (Finset.univ : Finset J).toList
  let Y (x : I → K) (a : J) (u : Symbol d pack.D) := encoded pack (X x) a.1 u a.2
  have hit (a : J) (j : Fin pack.w) :
      A.Has (fun x => batchInputs (X x) a.1 j a.2) := by
    unfold batchInputs
    by_cases h : a.1.val*pack.w+j.val < B
    · simp only [dite_eq_left h]
      exact ins _ _
    · simp only [dite_eq_right h]
      exact A.nil
  obtain ⟨C,cost,keep,read⟩ := A.repeatCalls l pack.E.cost Y
    (fun a _ V av => V.adder pack.E (fun x j => batchInputs (X x) a.1 j a.2)
      (fun j => av _ (hit a j)))
  refine ⟨C,?_,keep,fun q u z => read (q,z) (by simp [l]) u⟩
  have length : l.length = batchCount B pack.w * m^d := by
    simp only [l,J,Word,Finset.length_toList,Finset.card_univ,Fintype.card_prod,
      Fintype.card_fun,Fintype.card_fin]
  rw [length,mul_assoc,mul_comm (m^d)] at cost
  exact cost

end ThinMatmul.SectionThree
