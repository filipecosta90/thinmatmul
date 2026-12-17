import SectionThreeRead
import SectionThreeNetwork
import ThinMatmul.GroupedRectBank

/-! Run a finite family of scans, retaining the registers already read. -/
set_option autoImplicit false
namespace ThinMatmul.SectionThree
open GroupedRect SharedScan PacketRecovery Finset Polynomial
noncomputable section
variable {I K J : Type} [Field K]

theorem collect [Fintype J] (A : Bank K I) (cost : J → ℕ)
    (done : Bank K I → J → Prop)
    (stable : ∀ C D : Bank K I, C.Keeps D → ∀ j, done C j → done D j)
    (one : ∀ j, ∀ C : Bank K I, A.Keeps C → C.Builds (cost j) (fun D => done D j)) :
    A.Builds (∑ j, cost j) (fun D => ∀ j, done D j) := by
  classical
  suffices ∀ s : Finset J, A.Builds (∑ j ∈ s, cost j) (fun D => ∀ j ∈ s, done D j) by
    obtain ⟨D,h,k,d⟩ := this univ
    exact ⟨D,h,k,fun j => d j (mem_univ j)⟩
  intro s
  induction s using Finset.induction_on with
  | empty => exact ⟨A,by simp,A.self,by simp⟩
  | @insert j s hj ih =>
    obtain ⟨C,h,k,had⟩ := ih
    obtain ⟨D,h',k',havej⟩ := one j C k
    refine ⟨D,by rw [sum_insert hj];omega,Bank.thenKeep k k',?_⟩
    intro i hi
    rcases mem_insert.mp hi with rfl|h
    · exact havej
    · exact stable _ _ k' i (had i h)

variable {d B D m : ℕ} {γ : ℝ}

def scanCost (hd : 0 < d) (s : Fin d → Fin m → ℝ)
    (D a : ℕ) := ∑ j ∈ range d, Fintype.card (Keys hd s m a j) * layerWork m m D j

theorem starts_total (hd : 0 < d) (s : Fin d → Fin m → ℝ)
    (pack : Pack d (γ/1)) (D B : ℕ) :
    (∑ j : Fin (batchCount B pack.w) × Symbol d pack.D, 4 * scanCost hd s D j.2.1.val) =
      4*(batchCount B pack.w * (∑ a ∈ range d, pack.D * scanCost hd s D a)) := by
  simp only [Fintype.sum_prod_type,sum_const,card_univ,Fintype.card_fin,smul_eq_mul]
  rw [← Fin.sum_univ_eq_sum_range (f := fun a => pack.D * scanCost hd s D a)]
  simp only [← mul_sum]
  ring

def Answers (X : (I → K) → Fin B → Word d m → K)
    (M : Fin d → Fin m → Fin m → K[X]) (s : Fin d → Fin m → ℝ)
    (γ : ℝ) (D : ℕ) (A : Bank K I) :=
  ∀ n : Fin B, ∀ r : Word d m, (d:ℝ)*γ ≤ ∑ i, s i (r i) → ∀ k ≤ d*D,
    A.Has fun x => (evaluate M r (fun z => C (X x n z))).coeff k

end
end ThinMatmul.SectionThree
