import ThinMatmul.BinaryBatch
import ThinMatmul.PopulationSlots

/-!
# Binomial count and slot bounds for the binary batch

Only the ordinary and exchanged columns have positive weight.
The type class fits in the product of the two-branch alphabets.
-/
namespace ThinMatmul.BinaryBatch
open ThinMatmul.Interpolate ThinMatmul.Population
open ThinMatmul.BatchCanonical (nextCopies)
variable {p a b c d m n s r I V : Nat} {w : Labels s}

theorem prototype {j : Nat} (hj : j ≤ s) :
    ∃ w : Labels s, Binary w ∧ (List.ofFn w).count 0 = s-j ∧
      (List.ofFn w).count 3 = j ∧
      (typeWords w).length * (fact (s-j)*fact j) = fact s := by
  let h : (⟨0,j⟩ : Counts).Fits s := by simp [Counts.Fits,hj]
  obtain ⟨v,h₀,h₁,h₂,h₃⟩ := counts_labels h
  simp only [Counts.first,Nat.mul_zero,Nat.zero_add] at h₀
  refine ⟨v,?_,h₀,h₃,?_⟩
  · intro i
    have hi : v i ∈ List.ofFn v := List.mem_ofFn.mpr ⟨i,rfl⟩
    rcases four_cases (v i) with e|e|e|e
    · exact .inl e
    · have z := List.count_pos_iff.mpr (e ▸ hi : (1 : Fin 4) ∈ List.ofFn v)
      rw [h₁] at z
      exact False.elim (Nat.lt_irrefl _ z)
    · have z := List.count_pos_iff.mpr (e ▸ hi : (2 : Fin 4) ∈ List.ofFn v)
      rw [h₂] at z
      exact False.elim (Nat.lt_irrefl _ z)
    · exact .inr e
  · simpa [denominator,h₀,h₁,h₂,h₃,fact] using word_count v

theorem volume {L : Nat} (f : Fin 4 → Nat) (hw : Binary w)
    (size : (p+2)*f 0 + f 3 = (p+1)*L)
    (room : m^d ≤ (typeWords w).length) :
    m^d * ((p+2)^(List.ofFn w).count 0 * (List.ofFn (f ∘ w)).prod) ≤ (p+1)^s * L^s := by
  let g := fun i => if (i : Fin 4) = 0 ∨ i = 3 then f i else 0
  have matchG : g ∘ w = f ∘ w := funext fun i => ite_eq_left (hw i)
  have h := arrangement_volume (weighted (p+2) g) (l := List.ofFn w) List.length_ofFn
  rw [← exact_words w,weight_prod,List.map_ofFn,matchG] at h
  have val : weighted (p+2) g 0 + weighted (p+2) g 1 +
      weighted (p+2) g 2 + weighted (p+2) g 3 = (p+1)*L := by
    simp [weighted,g,size]
  rw [val,Nat.mul_pow] at h
  exact Nat.le_trans (Nat.mul_le_mul_right _ room) h

theorem slots {L : Nat} (f : Fin 4 → Nat) (hw : Binary w)
    (size : (p+2)*f 0 + f 3 = (p+1)*L)
    (hm : 0 < m) (room : m^d ≤ (typeWords w).length) :
    nextCopies I d m n * nextDot V p d n w * (List.ofFn (f ∘ w)).prod ≤ I*V*L^s := by
  let g := T d m n * (m+n-1)^d
  let h := (p+1)^s
  have z : n^d ≤ g := Nat.le_trans (Nat.pow_le_pow_left (by omega : n ≤ m+n-1) d)
    (Nat.le_mul_of_pos_left _ (T_bounds ..).1)
  have x : I/g * n^d ≤ I := Nat.le_trans (Nat.mul_le_mul_left _ z) (Nat.div_mul_le_self ..)
  have y := Nat.div_mul_le_self V h
  let t := (List.ofFn (f ∘ w)).prod
  change (m^d * (I/g)) * (V/h * n^d * (p+2)^(List.ofFn w).count 0) * t ≤ _
  rw [show (m^d*(I/g))*(V/h*n^d*(p+2)^(List.ofFn w).count 0)*t =
      (I/g*n^d)*(V/h)*(m^d*((p+2)^(List.ofFn w).count 0*t)) by ac_rfl]
  apply Nat.le_trans (Nat.mul_le_mul (Nat.mul_le_mul_right _ x) (volume f hw size room))
  rw [← Nat.mul_assoc,Nat.mul_assoc I]
  exact Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ y)

theorem slots_source (size : (p+1)*r = b+c+a) (hw : Binary w) (hm : 0 < m)
    (room : m^d ≤ (typeWords w).length) :
    nextCopies I d m n * nextDot V p d n w *
      (List.ofFn (sourceLength a b c ∘ w)).prod ≤ I*V*(b+r)^s := by
  apply slots _ hw _ hm room
  simp [sourceLength,Nat.mul_add,size]
  grind

theorem slots_target (size : (p+1)*r = b+c+a) (hw : Binary w) (hm : 0 < m)
    (room : m^d ≤ (typeWords w).length) :
    nextCopies I d m n * nextDot V p d n w *
      (List.ofFn (targetLength a b c ∘ w)).prod ≤ I*V*(b+r+a)^s := by
  apply slots _ hw _ hm room
  simp [targetLength,Nat.mul_add,size]
  grind

end ThinMatmul.BinaryBatch
