import SmoothOrders
import ThinMatmul.FourierSupply

/-! Produce the orders and common coefficient algebra for the
Fourier factorizations of Appendix I over an arbitrary field. -/
namespace ThinMatmul.SmoothOrders
open ThinMatmul.Fourier
variable {M w : ℕ}

def maximal (q : M.primeFactors) : Order :=
  let h := Nat.mem_primeFactors.mp q.property
  ⟨q.val, M.factorization q.val, Nat.prime_def.mp h.1, h.1.factorization_pos_of_dvd h.2.2 h.2.1⟩

def orders (M : ℕ) : List Order := (M.primeFactors.attach.sort (· ≤ ·)).map maximal

theorem maximal_mem (q : M.primeFactors) : maximal q ∈ orders M :=
  List.mem_map.mpr ⟨q, (Finset.mem_sort _).mpr (Finset.mem_attach _ q), rfl⟩

theorem common_eq (hm : 0 < M) : common (orders M) = M := by
  rw [common,orders,List.map_map]
  refine (List.Perm.prod_eq ((Finset.sort_perm_toList _ _).map _)).trans ?_
  rw [Finset.prod_map_toList]
  exact (Finset.prod_attach M.primeFactors (fun q => q ^ M.factorization q)).trans
    (Nat.prod_primeFactors_pow_factorization hm.ne').symm

def pick (hm : 0 < M) (hw : 0 < w) (dv : w ∣ M) (q : M.primeFactors) :
    Fourier.Part (orders M) :=
  ⟨maximal q, maximal_mem q, w.factorization q.val,
    (Nat.factorization_le_iff_dvd hw.ne' hm.ne').mpr dv q.val⟩

def parts (hm : 0 < M) (hw : 0 < w) (dv : w ∣ M) :=
  (M.primeFactors.attach.sort (· ≤ ·)).map (pick hm hw dv)

theorem distinct (hm : 0 < M) (hw : 0 < w) (dv : w ∣ M) :
    Distinct (parts hm hw dv) := by
  rw [Distinct,parts,List.pairwise_map]
  exact (List.nodup_iff_pairwise_ne.mp (Finset.sort_nodup _ _)).imp
    (fun {i j} h e => h (Subtype.ext e))

theorem parts_size (hm : 0 < M) (hw : 0 < w) (dv : w ∣ M) :
    ((parts hm hw dv).map Fourier.Part.size).prod = w := by
  rw [parts,List.map_map]
  refine (List.Perm.prod_eq ((Finset.sort_perm_toList _ _).map _)).trans ?_
  rw [Finset.prod_map_toList]
  refine (Finset.prod_attach M.primeFactors (fun q => q ^ w.factorization q)).trans ?_
  refine Eq.trans ?_ (Nat.prod_primeFactors_pow_factorization hw.ne').symm
  symm
  apply Finset.prod_subset (Nat.primeFactors_mono dv hm.ne')
  intro q mem ne
  have nd : ¬ q ∣ w := fun h => ne
    (Nat.mem_primeFactors.mpr ⟨(Nat.mem_primeFactors.mp mem).1,h,hw.ne'⟩)
  rw [Nat.factorization_eq_zero_of_not_dvd nd,pow_zero]

noncomputable section
universe u
variable {ι : Type} [Fintype ι] {K : Type u} [Field K] {H B s : ℕ}

/-- Each transform uses the same algebra. The small factors have
distinct primes and divide the same common modulus. -/
structure Plan (K : Type u) [Field K] (L : ι → ℕ) (H B s : ℕ) where
  l : List Order
  bounded : common l ≤ H*(B*s+2)^Fintype.card ι
  small : ∀ q ∈ l, q.size ≤ B*(B*s+2)
  c : K
  unit : c * (common l : K) = 1
  A : Fourier.Algebra K l
  factors : ι → List (Fourier.Part l)
  ok : ∀ i, Distinct (factors i)
  fit : ∀ i, let w := modulus (A.prepare c unit (factors i))
             L i ≤ w ∧ (w - L i)*s ≤ 2*L i

namespace Plan
variable {L : ι → ℕ} (P : Plan K L H B s)

def transform (i : ι) := P.A.transform P.c P.unit (P.factors i) (P.ok i)

theorem dimension : Fourier.rank P.l ≤ H*(B*s+2)^Fintype.card ι :=
  (rank_le P.l).trans P.bounded

end Plan

theorem field_transforms (K : Type u) [Field K] (L : ι → ℕ)
    (hb : 1 < B) (hs : 0 < s) (hh : 0 < H)
    (room : (B+1)*B*H ≤ 2^B) (range : ∀ i, s ≤ L i ∧ L i ≤ H) :
    Nonempty (Plan K L H B s) := by
  obtain ⟨p,hp,avoid⟩ : ∃ p : ℕ, p.Prime ∧ (ringChar K = p ∨ ringChar K = 0) := by
    rcases CharP.char_is_prime_or_zero K (ringChar K) with h|h
    · exact ⟨_,h,.inl rfl⟩
    · exact ⟨2,Nat.prime_two,.inr h⟩
  obtain ⟨w,M,hm,cop,size,fit,small⟩ := simultaneous L hp hb hs hh room range
  have nz : (common (orders M) : K) ≠ 0 := by
    rw [common_eq hm, Ne, ringChar.spec]
    rcases avoid with h|h
    · rw [h]; exact hp.coprime_iff_not_dvd.mp cop
    · simp [h,hm.ne']
  have hw (i : ι) := (hs.trans_le (range i).1).trans_le (fit i).1
  let A := Fourier.Algebra.make K (orders M)
  let f (i : ι) := parts hm (hw i) (fit i).2.2
  refine ⟨⟨orders M,by rwa [common_eq hm],?_,_,inv_mul_cancel₀ nz,A,f,
    fun i => distinct hm (hw i) (fit i).2.2,?_⟩⟩
  · intro q h
    obtain ⟨r,_,rfl⟩ := List.mem_map.mp h
    exact small r.val (Nat.mem_primeFactors.mp r.property).1
  · intro i
    dsimp only
    rw [Fourier.Algebra.order_eq,parts_size]
    exact ⟨(fit i).1,(fit i).2.1⟩

end
end ThinMatmul.SmoothOrders
