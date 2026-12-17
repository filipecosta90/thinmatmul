import SectionThreeDistance

/-! Linear combinations of a prescribed set of first forms.
All multipliers are independent of the first input. -/
set_option autoImplicit false
namespace ThinMatmul.SectionThree
open Finset SharedScan
noncomputable section
open scoped Classical

variable {K : Type} [CommRing K] {A B V : Type} {d m n p : ℕ}

def Represents (pool : A → V → K) (S : Finset A) (target : V → K) :=
  ∃ c : A → K, ∀ x, target x = ∑ e ∈ S, c e * pool e x

theorem from_entry {pool : A → V → K} {S : Finset A} {e : A} (h : e ∈ S) :
    Represents pool S (pool e) := by
  refine ⟨fun a => if a = e then 1 else 0,?_⟩
  intro x
  simp [ite_mul,h]

theorem Represents.enlarge {pool : A → V → K} {S T : Finset A} {f : V → K}
    (h : Represents pool S f) (sub : S ⊆ T) : Represents pool T f := by
  obtain ⟨c,g⟩ := h
  refine ⟨fun a => if a ∈ S then c a else 0,?_⟩
  intro x
  rw [g,← sum_subset sub (f := fun a => (if a ∈ S then c a else 0)*pool a x)
    (fun a _ ha => by simp [ha])]
  exact sum_congr rfl fun a ha => by simp [ha]

/-- Combine only nonzero branches. All of them use the same pool. -/
theorem combine [Fintype B] {pool : A → V → K} {S : Finset A} {f : V → K}
    (w : B → K) (g : B → V → K)
    (step : ∀ x, f x = ∑ j, w j * g j x)
    (h : ∀ j, w j ≠ 0 → Represents pool S (g j)) :
    Represents pool S f := by
  have get : ∀ j, ∃ c : A → K, ∀ x, w j * g j x = ∑ e ∈ S, c e * pool e x := by
    intro j
    by_cases p : w j = 0
    · exact ⟨fun _ => 0,fun x => by simp [p]⟩
    obtain ⟨c,ok⟩ := h j p
    exact ⟨fun e => w j * c e,fun x => by simp only [ok,mul_sum,mul_assoc]⟩
  choose c hc using get
  refine ⟨fun e => ∑ j, c j e,?_⟩
  intro x
  rw [step]
  simp only [hc,sum_mul]
  exact sum_comm

/-- Substitute the small support for each first form. -/
theorem substitute [DecidableEq B] {pool : A → V → K} {S : Finset A} {f : V → K}
    (h : Represents pool S f) {pool' : B → V → K} (T : A → Finset B)
    (p : ∀ a ∈ S, Represents pool' (T a) (pool a)) :
    Represents pool' (S.biUnion T) f := by
  obtain ⟨w,ok⟩ := h
  apply combine (B := ↥S) (fun a => w a) (fun a => pool a)
  · intro x
    rw [ok]
    exact (sum_finset_coe (fun a => w a * pool a x) S).symm
  · intro a _
    exact (p a a.property).enlarge fun x hx => mem_biUnion.mpr ⟨a,a.property,hx⟩

def tensor (M : Fin d → Fin n → Fin m → K) (r : Word d n)
    (x : Word d m → K) := evaluate M r x

theorem tensor_product (M : Fin d → Fin p → Fin n → K) (N : Fin d → Fin n → Fin m → K)
    (A : Fin d → Fin p → Fin m → K)
    (h : ∀ i a b, A i a b = ∑ t, M i a t * N i t b)
    (r : Word d p) (x : Word d m → K) :
    tensor A r x = ∑ t : Word d n, (∏ i, M i (r i) (t i)) * tensor N t x := by
  simp only [tensor,evaluate,h,mul_sum,Fintype.prod_sum,sum_mul,prod_mul_distrib,mul_assoc]
  rw [sum_comm]

def unit (a b : Fin m) : K := if a = b then 1 else 0

def mask (M : Fin m → Fin m → K) (S : Finset (Fin d)) (i : Fin d) :=
  if i ∈ S then M else unit

def stage (M : Fin m → Fin m → K) (S : Finset (Fin d)) := tensor (mask M S)

theorem empty_stage (M : Fin m → Fin m → K) (r : Word d m) :
    stage M ∅ r = fun x => x r := by
  funext x
  unfold stage tensor evaluate
  rw [sum_eq_single r]
  · simp [mask,unit]
  · intro t _ ne
    have : ∃ i, t i ≠ r i := Function.ne_iff.mp ne
    obtain ⟨i,h⟩ := this
    rw [prod_eq_zero (mem_univ i) (by simp [mask,unit,Ne.symm h]),zero_mul]
  · simp

theorem peel (M : Fin m → Fin m → K) (S T : Finset (Fin d)) (e : Disjoint S T)
    (r : Word d m) (x : Word d m → K) :
    stage M (S ∪ T) r x =
      ∑ t : Word d m, (∏ i, mask M S i (r i) (t i)) * stage M T t x := by
  apply tensor_product (mask M S) (mask M T)
  intro i a b
  by_cases hi : i ∈ S
  · have ht := Finset.disjoint_left.mp e hi
    simp [mask,unit,hi,ht]
  · by_cases ht : i ∈ T <;> simp [mask,unit,hi,ht]

end
end ThinMatmul.SectionThree
