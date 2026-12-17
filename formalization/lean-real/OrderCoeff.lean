import OrderReduce

namespace ThinMatmul.SmoothOrders.Select
open Finset Nat
variable {ι : Type} [Fintype ι] {H n : ℕ}

def binary (n : ℕ) : choices n := ⟨2,mem_primesLE.mpr ⟨by omega,prime_two⟩⟩
def coefficients (m e : choices n → ℕ) :=
  reduced (fun j => m j ^ e j) (binary n) (univ.sort (· ≤ ·))

theorem coefficients_spec (L : ι → ℕ) (m : choices n → ℕ) (w : choices n → ι → ℕ)
    (spec : ∀ j, Reserved n H L j.val (m j) (w j)) :
    let P := choices n
    let U := bound ι n H
    ∀ (e : P → ℕ) (E : ℕ), (∀ j, e j ≤ E) →
      let c := coefficients m e
      (∑ j, ((m j ^ e j : ℕ):ℤ)*c j = 1) ∧
        ∀ j, (c j).natAbs ≤ U^E + 1 + P.card*(U^E*U^E) := by
  intro P U
  let j₀ : P := ⟨2,mem_primesLE.mpr ⟨by omega,prime_two⟩⟩
  intro e E he
  have pos : 0 < U := (spec j₀).1.trans_le (spec j₀).2.2.1
  have escape (q : ℕ) (hq : q.Prime) : ∃ j : P, ¬ q ∣ m j ^ e j := by
    by_cases mem : q ≤ n^26+2
    · let j : P := ⟨q,mem_primesLE.mpr ⟨mem,hq⟩⟩
      exact ⟨j,hq.coprime_iff_not_dvd.mp ((spec j).2.1.pow_right _)⟩
    · exact ⟨j₀,fun hd => mem ((spec j₀).2.2.2.2.2.1 q hq (hq.dvd_of_dvd_pow hd))⟩
  simpa [coefficients,binary,j₀,P] using reduced_spec (D := U^E) (fun j => m j ^ e j)
    (l := univ.sort (· ≤ ·)) (fun j => (mem_sort _).mpr (mem_univ _)) j₀
    (fun j => ⟨Nat.pow_pos (spec j).1,(Nat.pow_le_pow_left (spec j).2.2.1 _).trans
      (Nat.pow_le_pow_right pos (he j))⟩) escape


end ThinMatmul.SmoothOrders.Select
