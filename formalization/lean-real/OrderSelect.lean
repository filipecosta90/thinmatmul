import OrderDigits

/-! A single scan of possible common multiples suffices. The lengths
are chosen independently among divisors of the candidate. Taking their
least common multiple can only improve the prime and prime-power bounds. -/
namespace ThinMatmul.SmoothOrders.Select
open Nat Finset
variable {ι : Type} [Fintype ι] {n H p M : ℕ} {L : ι → ℕ}

def fit (n M l w : ℕ) : Bool :=
  decide (l ≤ w ∧ w ≤ reservation n l ∧ w ∣ M ∧ w.primeFactors.card ≤ digitBound n l)

def order (n M l : ℕ) := Nat.findGreatest (fun x => fit n M l x = true) M

def accepts (L : ι → ℕ) (n p M : ℕ) : Bool :=
  decide (0 < M ∧ p.Coprime M ∧
    (∀ i, fit n M (L i) (order n M (L i)) = true) ∧
    (∀ q ∈ M.primeFactors, q ≤ n^26+2 ∧ q^(M.factorization q) ≤ n^4*(n^26+2)))

def candidate (L : ι → ℕ) (n H p : ℕ) :=
  Nat.findGreatest (fun M => accepts L n p M = true) (bound ι n H)

def lengths (L : ι → ℕ) (n H p : ℕ) (i : ι) := order n (candidate L n H p) (L i)

def modulus (L : ι → ℕ) (n H p : ℕ) := univ.lcm (lengths L n H p)

theorem available (hp : p.Prime) (hn : 2 ≤ n) (hh : 0 < H)
    (room : (n^4+1)*n^4*H ≤ 2^(n^4)) (span : ∀ i, n^22 ≤ L i ∧ L i ≤ H) :
    accepts L n p (candidate L n H p) = true := by
  obtain ⟨m,w,⟨pos,cp,cap,div,_,prime,power⟩,num⟩ := reserve_digits L hp hn hh room span
  apply Nat.findGreatest_spec (P := fun t => accepts L n p t = true) cap
  unfold accepts
  apply decide_eq_true
  refine ⟨pos,cp,fun i => ?_,fun q hq => ?_⟩
  · apply Nat.findGreatest_spec (P := fun t => fit n m (L i) t = true) (Nat.le_of_dvd pos (div i).2.2)
    exact decide_eq_true ⟨(div i).1,(div i).2.1,(div i).2.2,num i⟩
  · obtain ⟨a,b,_⟩ := mem_primeFactors.mp hq
    exact ⟨prime q a b,power q a⟩

theorem selected (hp : p.Prime) (hn : 2 ≤ n) (hh : 0 < H)
    (room : (n^4+1)*n^4*H ≤ 2^(n^4)) (span : ∀ i, n^22 ≤ L i ∧ L i ≤ H) :
    Reserved n H L p (modulus L n H p) (lengths L n H p) ∧
      ∀ i, (lengths L n H p i).primeFactors.card ≤ digitBound n (L i) := by
  let m := candidate L n H p
  let w := lengths L n H p
  let a := modulus L n H p
  have act := available hp hn hh room span
  unfold accepts at act
  obtain ⟨pos,cp,step,smooth⟩ := of_decide_eq_true act
  have found (i : ι) : L i ≤ w i ∧ w i ≤ reservation n (L i) ∧
      w i ∣ m ∧ (w i).primeFactors.card ≤ digitBound n (L i) :=
    of_decide_eq_true (step i)
  have dv : a ∣ m := Finset.lcm_dvd (fun i _ => (found i).2.2.1)
  have ap : 0 < a := Nat.pos_of_dvd_of_pos dv pos
  refine ⟨⟨ap,Nat.Coprime.of_dvd_right dv cp,(Nat.le_of_dvd pos dv).trans
      (Nat.findGreatest_le _),fun i => ⟨(found i).1,(found i).2.1,dvd_lcm (mem_univ i)⟩,
      rfl,fun q hq h => (smooth q (mem_primeFactors.mpr ⟨hq,dvd_trans h dv,pos.ne'⟩)).1,?_⟩,
    fun i => (found i).2.2.2⟩
  intro q hq
  by_cases fac : q ∣ m
  · have le := (Nat.factorization_le_iff_dvd ap.ne' pos.ne').mpr dv
    exact (Nat.pow_le_pow_right hq.pos (le q)).trans
      (smooth q (mem_primeFactors.mpr ⟨hq,fac,pos.ne'⟩)).2
  · change q ^ a.factorization q ≤ _
    rw [Nat.factorization_eq_zero_of_not_dvd (fun h => fac (dvd_trans h dv)),pow_zero]
    exact Nat.mul_pos (by positivity) (by omega)

end ThinMatmul.SmoothOrders.Select
