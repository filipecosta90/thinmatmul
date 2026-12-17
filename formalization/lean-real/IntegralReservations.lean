import IntegralOrders

/-!
# Prime exclusions and fixed reservations in Appendices H and L

A prime divisor of the common order divides at least one of the
two least common multiples. Only the bound for a full prime power
needs their product. Thus the exclusion list ends at n^26 + 2.
-/
namespace ThinMatmul.SmoothOrders
open Finset Nat
variable {ι : Type} [Fintype ι] {H n B s p q M : ℕ}

theorem prime_of_lcm (hq : q.Prime) (dv : q ∣ lcmUpto B) : q ≤ B := by
  have h := mem_primeFactors.mpr ⟨hq,dv,lcmUpto_ne_zero B⟩
  rw [primeFactors_lcmUpto] at h
  exact (mem_primesLE.mp h).1

theorem prime_bound (hs : 0 < s) (dv : M ∣ lcmUpto B * lcmUpto (B*s+2))
    (hq : q.Prime) (fac : q ∣ M) : q ≤ B*s+2 := by
  rcases hq.dvd_mul.mp (fac.trans dv) with left | right
  · exact (prime_of_lcm hq left).trans ((Nat.le_mul_of_pos_right B hs).trans
      (Nat.le_add_right _ _))
  · exact prime_of_lcm hq right

/-- The bound on prime divisors controls the list of characteristics.
The separate prime power bound controls the size of each root ring. -/
theorem simultaneous_sharp (L : ι → ℕ) (hp : p.Prime)
    (hb : 1 < B) (hs : 0 < s) (hh : 0 < H)
    (room : (B+1)*B*H ≤ 2^B) (range : ∀ i, s ≤ L i ∧ L i ≤ H) :
    ∃ (w : ι → ℕ) (M : ℕ), 0 < M ∧ p.Coprime M ∧ M ≤ H*(B*s+2)^Fintype.card ι ∧
      (∀ i, L i ≤ w i ∧ (w i - L i)*s ≤ 2*L i ∧ w i ∣ M) ∧
      M = univ.lcm w ∧
      (∀ q : ℕ, q.Prime → q ∣ M → q ≤ B*s+2) ∧
      (∀ q : ℕ, q.Prime → q^(M.factorization q) ≤ B*(B*s+2)) := by
  obtain ⟨w,M,mp,cop,size,fit,eq,dv⟩ := simultaneous_dvd L hp hb hs hh room range
  exact ⟨w,M,mp,cop,size,fit,eq,fun _ hq => prime_bound hs dv hq,
    fun _ hq => smooth (by omega) mp dv hq⟩

def reservation (n L : ℕ) := L + L/n^20

theorem fits_reservation {L w : ℕ} (hn : 2 ≤ n)
    (h : (w-L)*n^22 ≤ 2*L) : w ≤ reservation n L := by
  have hn2 : 2 ≤ n^2 := hn.trans (Nat.le_self_pow (by decide) n)
  have a : (w-L)*n^20 ≤ L := by
    apply Nat.le_of_mul_le_mul_right _ (by decide : 0 < 2)
    rw [Nat.mul_comm L]
    have z := Nat.mul_le_mul_left ((w-L)*n^20) hn2
    rw [Nat.mul_assoc _ _ (n^2),← pow_add] at z
    exact z.trans h
  have le := (Nat.le_div_iff_mul_le (by positivity : 0 < n^20)).mpr a
  unfold reservation
  omega

def choices (n : ℕ) := primesLE (n^26+2)
def bound (ι : Type) [Fintype ι] (n H : ℕ) := H*(n^26+2)^Fintype.card ι

def Reserved (n H : ℕ) (L : ι → ℕ) (p M : ℕ) (w : ι → ℕ) :=
  0 < M ∧ p.Coprime M ∧ M ≤ bound ι n H ∧
  (∀ i, L i ≤ w i ∧ w i ≤ reservation n (L i) ∧ w i ∣ M) ∧
  M = univ.lcm w ∧
  (∀ q : ℕ, q.Prime → q ∣ M → q ≤ n^26+2) ∧
  (∀ q : ℕ, q.Prime → q^(M.factorization q) ≤ n^4*(n^26+2))

theorem reserve (L : ι → ℕ) (hp : p.Prime) (hn : 2 ≤ n) (hh : 0 < H)
    (room : (n^4+1)*n^4*H ≤ 2^(n^4)) (range : ∀ i, n^22 ≤ L i ∧ L i ≤ H) :
    ∃ (M : ℕ) (w : ι → ℕ), Reserved n H L p M w := by
  have hb : 1 < n^4 := hn.trans (Nat.le_self_pow (by decide) n)
  have sharp := simultaneous_sharp L hp hb (by positivity : 0 < n^22) hh room range
  rw [← pow_add] at sharp
  obtain ⟨w,M,mp,cop,size,fit,eq,fac,power⟩ := sharp
  exact ⟨M,w,mp,cop,size,fun i => ⟨(fit i).1,fits_reservation hn (fit i).2.1,(fit i).2.2⟩,
    eq,fac,power⟩

/-- Bézout only uses the prime-divisor and coprimality conditions.
This also applies to a selected family with further digit constraints. -/
theorem combine_orders (L : ι → ℕ) (m : choices n → ℕ) (w : choices n → ι → ℕ)
    (spec : ∀ j, Reserved n H L j.val (m j) (w j)) :
    let P := choices n
    let U := bound ι n H
    ∀ (e : P → ℕ) (E : ℕ), (∀ j, e j ≤ E) →
      ∃ c : P → ℤ, (∑ j, ((m j ^ e j : ℕ):ℤ)*c j = 1) ∧
        ∀ j, (c j).natAbs ≤ U^E + 1 + P.card*(U^E*U^E) := by
  classical
  intro P U
  let j₀ : P := ⟨2,mem_primesLE.mpr ⟨by omega,prime_two⟩⟩
  intro e E he
  have pos : 0 < U := (spec j₀).1.trans_le (spec j₀).2.2.1
  have escape (q : ℕ) (hq : q.Prime) : ∃ j : P, ¬ q ∣ m j ^ e j := by
    by_cases mem : q ≤ n^26+2
    · let j : P := ⟨q,mem_primesLE.mpr ⟨mem,hq⟩⟩
      exact ⟨j,hq.coprime_iff_not_dvd.mp ((spec j).2.1.pow_right _)⟩
    · exact ⟨j₀,fun hd => mem ((spec j₀).2.2.2.2.2.1 q hq (hq.dvd_of_dvd_pow hd))⟩
  simpa using bounded_coefficients (D := U^E) (fun j => m j ^ e j) j₀
    (fun j => ⟨Nat.pow_pos (spec j).1,(Nat.pow_le_pow_left (spec j).2.2.1 _).trans
      (Nat.pow_le_pow_right pos (he j))⟩) escape

/-- One order per excluded prime and transform length. In particular
the reservation is fixed before any choice of characteristic. -/
theorem integral_reservations (L : ι → ℕ) (hn : 2 ≤ n) (hh : 0 < H)
    (room : (n^4+1)*n^4*H ≤ 2^(n^4)) (range : ∀ i, n^22 ≤ L i ∧ L i ≤ H) :
    let P := choices n
    let U := bound ι n H
    ∃ (m : P → ℕ) (w : P → ι → ℕ),
      (∀ j, Reserved n H L j.val (m j) (w j)) ∧
      ∀ (e : P → ℕ) (E : ℕ), (∀ j, e j ≤ E) →
        ∃ c : P → ℤ, (∑ j, ((m j ^ e j : ℕ):ℤ)*c j = 1) ∧
          ∀ j, (c j).natAbs ≤ U^E + 1 + P.card*(U^E*U^E) := by
  classical
  intro P U
  choose m w spec using fun j : P => reserve L (mem_primesLE.mp j.property).2 hn hh room range
  exact ⟨m,w,spec,combine_orders L m w spec⟩

variable {k h : ℕ}

theorem supply_bits (hn : n ≤ 2^k) (hh : H ≤ 2^h) (fit : 8*k+1+h ≤ n^4) :
    (n^4+1)*n^4*H ≤ 2^(n^4) := by
  have a : n^4 ≤ 2^(k*4) := by rw [pow_mul]; exact Nat.pow_le_pow_left hn _
  have b : n^4+1 ≤ 2^(k*4+1) := by
    rw [pow_succ 2 (k*4)]
    have : 0 < 2^(k*4) := by positivity
    omega
  refine (Nat.mul_le_mul (Nat.mul_le_mul b a) hh).trans ?_
  rw [← pow_add,← pow_add]
  exact Nat.pow_le_pow_right (by decide) (by omega)

/-- The coefficient bit budget depends linearly on the clearing
exponent E and on the logarithm of the largest order. -/
theorem coefficient_bits (ι : Type) [Fintype ι] (hn : n ≤ 2^k) (hh : H ≤ 2^h) (E : ℕ) :
    let u := bound ι n H
    let d := k*26+3
    u^E+1+(choices n).card*(u^E*u^E) ≤ 2^(d+2*((h+d*Fintype.card ι)*E)) := by
  intro u d
  have a : n^26 ≤ 2^(k*26) := by rw [pow_mul]; exact Nat.pow_le_pow_left hn _
  have b : n^26+5 ≤ 2^d := by
    unfold d
    rw [pow_add]
    have : 0 < 2^(k*26) := by positivity
    omega
  have c : (choices n).card+2 ≤ 2^d := by
    rw [choices,primesLE_eq_filter_range]
    have le := Finset.card_filter_le (Finset.range (n^26+2+1)) Nat.Prime
    rw [Finset.card_range] at le
    omega
  let r := (h+d*Fintype.card ι)*E
  have e : u^E ≤ 2^r := by
    unfold r
    rw [pow_mul,pow_add,pow_mul]
    exact Nat.pow_le_pow_left (Nat.mul_le_mul hh
      (Nat.pow_le_pow_left (show n^26+2 ≤ 2^d by omega) _)) _
  have f := Nat.mul_le_mul e e
  have g : 2^r ≤ 2^r * 2^r := Nat.le_mul_of_pos_right _ (by positivity)
  have j : 0 < 2^r := by positivity
  change _ ≤ 2^(d+2*r)
  rw [pow_add 2 d (2*r),two_mul,pow_add 2 r r]
  refine Nat.le_trans ?_ (Nat.mul_le_mul c (Nat.le_refl _))
  rw [Nat.add_mul]
  have := Nat.mul_le_mul_left (choices n).card f
  omega

/-- Both root lengths and every nonempty packed column have
sufficient length for the choice s = n^22, in either orientation. -/
def TransformLength (n k L : ℕ) := L = 2^n ∨ L = 2^(n+1) ∨
  ∃ d t : ℕ, 0 < d ∧ 0 < t ∧ L = (2^(40*k))^d + t - 1

theorem transform_lower {L : ℕ} (hn : n ≤ 2^k) (large : 22*k ≤ n)
    (kind : TransformLength n k L) : n^22 ≤ L := by
  apply (Nat.pow_le_pow_left hn 22).trans
  rw [← pow_mul]
  rcases kind with rfl|rfl|⟨d,t,hd,ht,rfl⟩
  · exact Nat.pow_le_pow_right (by decide) (by omega)
  · exact Nat.pow_le_pow_right (by decide) (by omega)
  · have step := Nat.pow_le_pow_right (by decide : 0 < 2)
      (show k*22 ≤ 40*k by omega)
    exact step.trans ((Nat.le_self_pow hd.ne' _).trans (by omega))

theorem transform_reservations (L : ι → ℕ) (hn : 2 ≤ n) (bits : n ≤ 2^k)
    (large : 22*k ≤ n) (room : 8*k+1+h ≤ n^4)
    (kind : ∀ i, TransformLength n k (L i)) (size : ∀ i, L i ≤ 2^h) :
    let P := choices n
    let d := k*26+3
    ∃ (m : P → ℕ) (w : P → ι → ℕ),
      (∀ j, Reserved n (2^h) L j.val (m j) (w j)) ∧
      ∀ (e : P → ℕ) (E : ℕ), (∀ j, e j ≤ E) →
        ∃ c : P → ℤ, (∑ j, ((m j ^ e j : ℕ):ℤ)*c j = 1) ∧
          ∀ j, (c j).natAbs ≤ 2^(d+2*((h+d*Fintype.card ι)*E)) := by
  obtain ⟨m,w,spec,coeff⟩ := integral_reservations L hn (by positivity : 0 < 2^h)
    (supply_bits bits (Nat.le_refl _) room) (fun i => ⟨transform_lower bits large (kind i),size i⟩)
  refine ⟨m,w,spec,?_⟩
  intro e E he
  obtain ⟨c,one,small⟩ := coeff e E he
  exact ⟨c,one,fun j => (small j).trans (coefficient_bits ι bits (Nat.le_refl (2^h)) E)⟩

universe u
variable (K : Type u) [Field K] {L w : ι → ℕ}

/-- A single reservation is sufficient in characteristic zero, or
when the excluded prime is the characteristic of the field. -/
theorem Reserved.scale_ne_zero (r : Reserved n H L p M w)
    (avoid : ringChar K = p ∨ ringChar K = 0) (e : ℕ) :
    (M : K)^e ≠ 0 := by
  apply pow_ne_zero
  rw [Ne,ringChar.spec]
  rcases CharP.char_is_prime_or_zero K (ringChar K) with hp|hz
  · have eq : ringChar K = p := avoid.resolve_right hp.ne_zero
    exact hp.coprime_iff_not_dvd.mp (by rw [eq]; exact r.2.1)
  · simp [hz,r.1.ne']

theorem Reserved.divide (r : Reserved n H L p M w)
    (avoid : ringChar K = p ∨ ringChar K = 0) (e : ℕ) (x : K) :
    ((M^e : ℕ) : K)*x / ((M^e : ℕ) : K) = x := by
  rw [Nat.cast_pow,mul_comm,mul_div_cancel_right₀ _ (r.scale_ne_zero K avoid e)]

/-- Choose the padded orders once for the given field, independently
of the clearing exponent. -/
theorem field_shortcut (L : ι → ℕ) (hn : 2 ≤ n) (bits : n ≤ 2^k)
    (large : 22*k ≤ n) (room : 8*k+1+h ≤ n^4)
    (kind : ∀ i, TransformLength n k (L i)) (size : ∀ i, L i ≤ 2^h) :
    ∃ (p M : ℕ) (w : ι → ℕ), p.Prime ∧ (ringChar K = p ∨ ringChar K = 0) ∧
      Reserved n (2^h) L p M w ∧ ∀ e : ℕ, (M : K)^e ≠ 0 ∧
        ∀ x : K, ((M^e : ℕ) : K)*x / ((M^e : ℕ) : K) = x := by
  obtain ⟨p,hp,avoid⟩ : ∃ p : ℕ, p.Prime ∧ (ringChar K = p ∨ ringChar K = 0) := by
    rcases CharP.char_is_prime_or_zero K (ringChar K) with hp|hz
    · exact ⟨_,hp,.inl rfl⟩
    · exact ⟨2,prime_two,.inr hz⟩
  obtain ⟨M,w,r⟩ := reserve L hp hn (by positivity : 0 < 2^h)
    (supply_bits bits (Nat.le_refl _) room) (fun i => ⟨transform_lower bits large (kind i),size i⟩)
  exact ⟨p,M,w,hp,avoid,r,fun e => ⟨r.scale_ne_zero K avoid e,r.divide K avoid e⟩⟩

/-- Even if the simultaneous list has already been constructed, one
entry suffices. Above the cutoff every entry works. -/
theorem field_choice (m : choices n → ℕ) (orders : choices n → ι → ℕ)
    (spec : ∀ j, Reserved n H L j.val (m j) (orders j)) :
    ∃ j : choices n, ∀ e : ℕ, (m j : K)^e ≠ 0 := by
  let j₀ : choices n := ⟨2,mem_primesLE.mpr ⟨by omega,prime_two⟩⟩
  rcases CharP.char_is_prime_or_zero K (ringChar K) with hp|hz
  · by_cases small : ringChar K ≤ n^26+2
    · let j : choices n := ⟨ringChar K,mem_primesLE.mpr ⟨small,hp⟩⟩
      exact ⟨j,(spec j).scale_ne_zero K (.inl rfl)⟩
    · refine ⟨j₀,fun e => pow_ne_zero e ?_⟩
      rw [Ne,ringChar.spec]
      exact fun dv => small ((spec j₀).2.2.2.2.2.1 _ hp dv)
  · exact ⟨j₀,(spec j₀).scale_ne_zero K (.inr hz)⟩

end ThinMatmul.SmoothOrders
