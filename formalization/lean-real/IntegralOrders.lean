import ThinMatmul.IntegralCombine
import PaddedTransforms
import Mathlib.RingTheory.PrincipalIdealDomain

/-!
# Common dimensions and bounded integer combinations for Appendix F

Choose one modulus avoiding each possible small prime. Raising the
moduli to arbitrary (and different) powers preserves the gcd. Reduce
the Bézout coefficients modulo the first multiplier and absorb all
quotients into its coefficient.
-/
namespace ThinMatmul.SmoothOrders
open Finset
variable {ι : Type} [Fintype ι] {D : ℕ}

theorem primitive (f : ι → ℕ) (escape : ∀ p : ℕ, p.Prime → ∃ i, ¬ p ∣ f i) :
    ∃ c : ι → ℤ, ∑ i, (f i : ℤ)*c i = 1 := by
  let g := univ.gcd (fun i => (f i : ℤ))
  have one : g.natAbs = 1 := by
    by_contra h
    obtain ⟨i,hi⟩ := escape _ (Nat.minFac_prime h)
    have d : g ∣ (f i : ℤ) := Finset.gcd_dvd (mem_univ i)
    have dv := Int.natAbs_dvd_natAbs.mpr d
    rw [Int.natAbs_natCast] at dv
    exact hi ((Nat.minFac_dvd _).trans dv)
  obtain ⟨c,h⟩ := univ.gcd_eq_sum_mul (fun i => (f i : ℤ))
  change g = _ at h
  rcases (show g = 1 ∨ g = -1 by omega) with a|a
  · exact ⟨c, h.symm.trans a⟩
  · refine ⟨fun i => -c i,?_⟩
    simp only [mul_neg,sum_neg_distrib,← h,a,neg_neg]

theorem bounded_coefficients (f : ι → ℕ) (j : ι) (h : ∀ i, 0 < f i ∧ f i ≤ D)
    (escape : ∀ p : ℕ, p.Prime → ∃ i, ¬ p ∣ f i) :
    ∃ c : ι → ℤ, (∑ i, (f i : ℤ)*c i = 1) ∧
      ∀ i, (c i).natAbs ≤ D + 1 + Fintype.card ι * (D*D) := by
  classical
  obtain ⟨c,hc⟩ := primitive f escape
  let a : ℤ := f j
  have ha : 0 < a := by unfold a; exact_mod_cast (h j).1
  let r (i : ι) := c i % a
  let k := ∑ i, (f i : ℤ)*(c i / a)
  have eq : (∑ i, (f i : ℤ)*r i) + a*k = 1 := by
    rw [← hc,show k = ∑ i, (f i : ℤ)*(c i / a) from rfl,mul_sum,← sum_add_distrib]
    apply sum_congr rfl
    intro i _
    rw [mul_left_comm a,← mul_add]
    exact congrArg ((f i : ℤ)*·) (Int.emod_add_mul_ediv _ _)
  have hr (i : ι) : 0 ≤ r i ∧ r i ≤ (D:ℤ) := by
    have hd := (h j).2
    exact ⟨Int.emod_nonneg _ ha.ne', (Int.emod_lt_of_pos _ ha).le.trans (by unfold a; exact_mod_cast hd)⟩
  have lo : 0 ≤ ∑ i, (f i : ℤ)*r i :=
    sum_nonneg (fun i _ => mul_nonneg (by positivity) (hr i).1)
  have hi : (∑ i, (f i : ℤ)*r i) ≤ (Fintype.card ι : ℤ)*(D*D : ℤ) := by
    simpa using (sum_le_card_nsmul univ (fun i => (f i : ℤ)*r i) ((D:ℤ)*D)
      (fun i _ => mul_le_mul (by exact_mod_cast (h i).2) (hr i).2 (hr i).1 (by positivity)))
  have hk : k.natAbs ≤ 1 + Fintype.card ι * (D*D) := by
    have h₁ : k.natAbs ≤ (a*k).natAbs := by
      rw [Int.natAbs_mul]
      exact Nat.le_mul_of_pos_left _ (by omega)
    have main : (a*k).natAbs ≤ 1 + Fintype.card ι * (D*D) := by
      have bound : |a*k| ≤ 1 + (Fintype.card ι:ℤ)*(D*D:ℤ) := by
        rw [abs_le]; constructor <;> omega
      rw [← Int.natCast_natAbs] at bound
      exact_mod_cast bound
    exact h₁.trans main
  refine ⟨fun i => r i + if i = j then k else 0,?_,?_⟩
  · simp only [mul_add, sum_add_distrib,mul_ite,mul_zero,sum_ite_eq',mem_univ,ite_true]
    exact eq
  · intro i
    have hr' : (r i).natAbs ≤ D := by have := hr i; omega
    refine (Int.natAbs_add_le _ _).trans ?_
    split <;> omega


/-- Simultaneous reservations and coprime clearing factors. -/
theorem common_reservations {H B s : ℕ} (L : ι → ℕ)
    (hb : 1 < B) (hs : 0 < s) (hh : 0 < H)
    (room : (B+1)*B*H ≤ 2^B) (range : ∀ i, s ≤ L i ∧ L i ≤ H) :
    let P := Nat.primesLE (B*(B*s+2))
    let U := H*(B*s+2)^Fintype.card ι
    ∃ (m : P → ℕ) (w : P → ι → ℕ) (R : ι → ℕ),
      (∀ i, L i ≤ R i ∧ (R i-L i)*s ≤ 2*L i) ∧
      (∀ j, 0 < m j ∧ m j ≤ U ∧
        (∀ i, L i ≤ w j i ∧ w j i ≤ R i ∧ w j i ∣ m j) ∧
        (∀ q : ℕ, q.Prime → q^((m j).factorization q) ≤ B*(B*s+2))) ∧
      ∀ (e : P → ℕ) (E : ℕ), (∀ j, e j ≤ E) →
        ∃ c : P → ℤ, (∑ j, ((m j ^ e j : ℕ):ℤ)*c j = 1) ∧
          ∀ j, (c j).natAbs ≤ U^E + 1 + P.card*(U^E*U^E) := by
  classical
  intro P U
  have bd : 2 ≤ B*(B*s+2) := Nat.le_trans hb (Nat.le_mul_of_pos_right _ (by omega))
  let j₀ : P := ⟨2,Nat.mem_primesLE.mpr ⟨bd,Nat.prime_two⟩⟩
  choose w m spec using fun p : P => simultaneous L (Nat.mem_primesLE.mp p.property).2 hb hs hh room range
  let R (i : ι) := univ.sup (fun j => w j i)
  have top (j : P) (i : ι) : w j i ≤ R i := Finset.le_sup (f := fun j => w j i) (mem_univ j)
  refine ⟨m,w,R,?_,?_,?_⟩
  · intro i
    have ne : (univ : Finset P).Nonempty := ⟨j₀,mem_univ _⟩
    obtain ⟨j,_,h⟩ := Finset.exists_mem_eq_sup univ ne (fun j => w j i)
    have eq : R i = w j i := h
    rw [eq]
    exact ⟨((spec j).2.2.2.1 i).1,((spec j).2.2.2.1 i).2.1⟩
  · intro j
    exact ⟨(spec j).1,(spec j).2.2.1,
      fun i => ⟨((spec j).2.2.2.1 i).1,top j i,((spec j).2.2.2.1 i).2.2⟩,(spec j).2.2.2.2⟩
  · intro e E he
    have pos : 0 < U := (spec j₀).1.trans_le (spec j₀).2.2.1
    have escape (q : ℕ) (hq : q.Prime) : ∃ j : P, ¬ q ∣ m j ^ e j := by
      by_cases mem : q ≤ B*(B*s+2)
      · let j : P := ⟨q,Nat.mem_primesLE.mpr ⟨mem,hq⟩⟩
        exact ⟨j, hq.coprime_iff_not_dvd.mp ((spec j).2.1.pow_right _)⟩
      · refine ⟨j₀,fun hd => mem ?_⟩
        have a := hq.factorization_pos_of_dvd (spec j₀).1.ne' (hq.dvd_of_dvd_pow hd)
        have b := Nat.pow_le_pow_right hq.pos (show 1 ≤ (m j₀).factorization q from a)
        rw [pow_one] at b
        exact b.trans ((spec j₀).2.2.2.2 q hq)
    simpa using bounded_coefficients (D := U^E) (fun j => m j ^ e j) j₀
      (fun j => ⟨Nat.pow_pos (spec j).1,(Nat.pow_le_pow_left (spec j).2.2.1 _).trans
        (Nat.pow_le_pow_right pos (he j))⟩) escape

end ThinMatmul.SmoothOrders

namespace ThinMatmul.IntegralCombine
open Finset ThinMatmul.FiniteFormula

/-- Common reservations supply the integer coefficients before any
vector grouping. Only the exceptional rows add across the lists. -/
theorem merge {ι : Type} [Fintype ι] {b k : ℕ} {r e a : ι → ℕ}
    (F : ∀ i, Raw ℤ b k (r i) (e i)) (multiple : ∀ i, Multiple (F i) (a i))
    (c : ι → ℤ) (one : ∑ i, (a i:ℤ)*c i = 1) :
    ∃ G : Raw ℤ b k (∑ i, r i) (∑ i, e i), G.Correct ∧
      (wires G).length = ∑ i, r i ∧
      (rows b (∑ i, e i)).entries.countP (fun i => !marked i) = b*b ∧
      (rows b (∑ i, e i)).entries.countP marked = ∑ i, e i := by
  classical
  let piece (i : ι) : Piece b k := ⟨r i,e i,F i,a i,c i,multiple i⟩
  let l := univ.toList.map piece
  have h : combination l = 1 := by
    rw [combination, ScanCircuit.sumOn, show l = univ.toList.map piece from rfl,
      List.map_map,Finset.sum_map_toList]
    simpa [Function.comp_def,piece,mul_comm] using one
  have hr : (l.map Piece.products).sum = ∑ i, r i := by
    rw [show l = univ.toList.map piece from rfl,List.map_map,Finset.sum_map_toList]; rfl
  have he : (l.map Piece.exceptional).sum = ∑ i, e i := by
    rw [show l = univ.toList.map piece from rfl,List.map_map,Finset.sum_map_toList]; rfl
  have out := combining_lists l h
  rw [hr,he] at out
  obtain ⟨G,ok,len,_,rows⟩ := out
  exact ⟨G,ok,len,rows⟩

end ThinMatmul.IntegralCombine
