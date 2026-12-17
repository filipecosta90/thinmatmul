import Mathlib.NumberTheory.Chebyshev

/-!
# Simultaneous padding for Appendix I

Take a divisor of the characteristic-free part of lcm(1,...,B)
of size close to the longest transform. For each shorter transform
take another divisor of that common divisor. This replaces the
prefix order on the prime powers with a maximality argument.
-/
namespace ThinMatmul.SmoothOrders
open Nat Finset
variable {p B H s L D : ℕ}

/-- Removing one prime costs a factor at most B. -/
theorem supply (hp : p.Prime) (hb : 0 < B) (room : (B+1)*B*H ≤ 2^B) :
    ∃ U : ℕ, H ≤ U ∧ U ∣ lcmUpto B ∧ p.Coprime U := by
  let f (q : ℕ) := q ^ q.log B
  let U := ∏ q ∈ (primesLE B).erase p, f q
  have cop : p.Coprime U := by
    apply Nat.Coprime.prod_right
    intro q h
    obtain ⟨ne,mem⟩ := mem_erase.mp h
    exact ((Nat.coprime_primes hp (mem_primesLE.mp mem).2).mpr ne.symm).pow_right _
  have h : lcmUpto B ≤ B * U ∧ U ∣ lcmUpto B := by
    rw [lcmUpto_eq_prod_pow_log]
    by_cases mem : p ∈ primesLE B
    · change (∏ q ∈ primesLE B, f q) ≤ B*U ∧ U ∣ ∏ q ∈ primesLE B, f q
      rw [← mul_prod_erase _ f mem]
      exact ⟨Nat.mul_le_mul_right U (Nat.pow_log_le_self _ hb.ne'),dvd_mul_left U _⟩
    · dsimp [U,f]
      rw [erase_eq_of_notMem mem]
      exact ⟨Nat.le_mul_of_pos_left _ hb,dvd_rfl⟩
  refine ⟨U,?_,h.2,cop⟩
  apply Nat.le_of_mul_le_mul_left _ (Nat.mul_pos (Nat.succ_pos B) hb)
  rw [Nat.mul_assoc _ B U]
  exact room.trans ((Chebyshev.two_pow_le_mul_lcmUpto B).trans (Nat.mul_le_mul_left _ h.1))

/-- A largest divisor up to L is at least L/B if the product has
only small prime factors and is itself at least L/B. -/
theorem divisor (dv : D ∣ lcmUpto B) (hL : 0 < L) (big : L < B*D) :
    ∃ d : ℕ, 0 < d ∧ d ∣ D ∧ d ≤ L ∧ L < B*d := by
  let d := Nat.findGreatest (fun i => i ∣ D) L
  have dd : d ∣ D := Nat.findGreatest_spec (P := fun i => i ∣ D) (show 1 ≤ L from hL) (one_dvd D)
  have pos : 1 ≤ d := Nat.le_findGreatest (P := fun i => i ∣ D) hL (one_dvd D)
  refine ⟨d,pos,dd,Nat.findGreatest_le L,?_⟩
  obtain ⟨k,hk⟩ := dd
  by_cases one : k = 1
  · rwa [show d = D by simpa [one] using hk.symm]
  have pr := Nat.minFac_prime one
  have dk := Nat.mul_dvd_mul_left d (Nat.minFac_dvd k)
  rw [← hk] at dk
  have sm : k.minFac ≤ B := by
    have a := (dvd_mul_left k.minFac d).trans (dk.trans dv)
    have mem := Nat.mem_primeFactors.mpr ⟨pr,a,Nat.lcmUpto_ne_zero B⟩
    rw [Nat.primeFactors_lcmUpto] at mem
    exact (Nat.mem_primesLE.mp mem).1
  by_contra! low
  have lt := (Nat.mul_le_mul_right d sm).trans low
  rw [Nat.mul_comm] at lt
  have le : d * k.minFac ≤ d := Nat.le_findGreatest (P := fun i => i ∣ D) lt dk
  exact (Nat.not_le.mpr (lt_mul_of_one_lt_right (show 0 < d from pos) pr.one_lt)) le


theorem multiplier (hp : p.Prime) (hd : 0 < D) (low : L < D*B) :
    ∃ m : ℕ, 0 < m ∧ p.Coprime m ∧ m ≤ B+2 ∧ L ≤ D*m ∧ D*m ≤ L+2*D := by
  have bound : L / D < B := (Nat.div_lt_iff_lt_mul hd).mpr (by rwa [Nat.mul_comm])
  have prod := Nat.div_add_mod L D
  have rem := Nat.mod_lt L hd
  by_cases h : p ∣ L / D + 1
  · have ok : ¬p ∣ L / D + 2 := by
      intro hh
      have sub := Nat.dvd_sub hh h
      rw [show L / D + 2 - (L / D + 1) = 1 by omega] at sub
      exact hp.not_dvd_one sub
    refine ⟨L/D + 2,Nat.succ_pos _,hp.coprime_iff_not_dvd.mpr ok,by omega,?_⟩
    rw [Nat.mul_add, Nat.mul_comm D 2]
    omega
  · refine ⟨L/D + 1,Nat.succ_pos _,hp.coprime_iff_not_dvd.mpr h,by omega,?_⟩
    rw [Nat.mul_add,Nat.mul_one]
    omega

theorem pad (hp : p.Prime) (hs : 0 < s)
    (dv : D ∣ lcmUpto B) (hL : s ≤ L) (big : L < B*D) :
    ∃ w m : ℕ, 0 < m ∧ m ≤ B*s+2 ∧ p.Coprime m ∧
      L ≤ w ∧ (w-L)*s ≤ 2*L ∧ w ∣ D*m := by
  obtain ⟨d,hd,dd,sm,large⟩ := divisor dv ((Nat.le_div_iff_mul_le hs).mpr
    (show 1*s ≤ L by simpa using hL)) (lt_of_le_of_lt (Nat.div_le_self L s) big)
  have low := (Nat.div_lt_iff_lt_mul hs).mp large
  rw [Nat.mul_comm B d, Nat.mul_assoc] at low
  obtain ⟨m,hm,cm,bound,lo,hi⟩ := multiplier hp hd low
  refine ⟨d*m,m,hm,bound,cm,lo,?_,Nat.mul_dvd_mul_right dd _⟩
  calc
    _ ≤ (2*d)*s := Nat.mul_le_mul_right _ (by omega)
    _ ≤ 2*L := by rw [Nat.mul_assoc]; exact Nat.mul_le_mul_left _ ((Nat.le_div_iff_mul_le hs).mp sm)

theorem smooth {M : ℕ} (hb : 0 < B) (pos : 0 < M)
    (h : M ∣ lcmUpto B * lcmUpto (B*s+2)) {q : ℕ} (hq : q.Prime) :
    q^(M.factorization q) ≤ B*(B*s+2) := by
  have b := lcmUpto_pos B
  have c := lcmUpto_pos (B*s+2)
  have le := (Nat.factorization_le_iff_dvd pos.ne' (Nat.mul_pos b c).ne').mpr h q
  rw [Nat.factorization_mul b.ne' c.ne',Finsupp.add_apply,
    Nat.factorization_lcmUpto B hq, Nat.factorization_lcmUpto (B*s+2) hq] at le
  refine (Nat.pow_le_pow_right hq.pos le).trans ?_
  rw [pow_add]
  exact Nat.mul_le_mul (Nat.pow_log_le_self q hb.ne') (Nat.pow_log_le_self q (by omega))

/-- A common modulus for a finite collection of transforms.
Take B = n⁴ and s = n²². Avoid p in positive characteristic,
or choose any prime to omit in characteristic zero. -/
theorem simultaneous_dvd {ι : Type} [Fintype ι] (L : ι → ℕ)
    (hp : p.Prime) (hb : 1 < B) (hs : 0 < s) (hh : 0 < H)
    (room : (B+1)*B*H ≤ 2^B) (range : ∀ i, s ≤ L i ∧ L i ≤ H) :
    ∃ (w : ι → ℕ) (M : ℕ), 0 < M ∧ p.Coprime M ∧ M ≤ H*(B*s+2)^Fintype.card ι ∧
      (∀ i, L i ≤ w i ∧ (w i - L i)*s ≤ 2*L i ∧ w i ∣ M) ∧
      M = univ.lcm w ∧ M ∣ lcmUpto B * lcmUpto (B*s+2) := by
  classical
  obtain ⟨U,hu,dv,cu⟩ := supply hp (by omega : 0 < B) room
  obtain ⟨D,hd,du,small,large⟩ := divisor dv hh
    (hu.trans_lt (lt_mul_of_one_lt_left (hh.trans_le hu) hb))
  choose w m spec using (fun i => pad hp hs (du.trans dv)
    (range i).1 ((range i).2.trans_lt large))
  let M := univ.lcm w
  have div : M ∣ D * ∏ i, m i := by
    apply Finset.lcm_dvd
    intro i hi
    exact (spec i).2.2.2.2.2.trans (mul_dvd_mul dvd_rfl (dvd_prod_of_mem m hi))
  have pos := Nat.mul_pos hd (show 0 < ∏ i, m i from prod_pos (fun i _ => (spec i).1))
  have mp : 0 < M := Nat.pos_of_dvd_of_pos div pos
  refine ⟨w,M,mp,?_,?_,?_,?_⟩
  · exact ((cu.of_dvd_right du).mul_right
      (Nat.Coprime.prod_right (fun i _ => (spec i).2.2.1))).of_dvd_right div
  · apply (Nat.le_of_dvd pos div).trans
    apply Nat.mul_le_mul small
    simpa using (prod_le_prod (s := univ) (f := m) (g := fun _ => B*s+2)
      (fun i _ => (spec i).2.1))
  · exact fun i => ⟨(spec i).2.2.2.1,(spec i).2.2.2.2.1,Finset.dvd_lcm (mem_univ i)⟩
  · refine ⟨rfl,?_⟩
    apply Finset.lcm_dvd
    intro i hi
    apply (spec i).2.2.2.2.2.trans
    apply mul_dvd_mul (du.trans dv)
    exact Finset.dvd_lcm (f := id) (mem_Icc.mpr ⟨(spec i).1,(spec i).2.1⟩)

/-- The maximal prime powers in the common order remain polynomial. -/
theorem simultaneous {ι : Type} [Fintype ι] (L : ι → ℕ)
    (hp : p.Prime) (hb : 1 < B) (hs : 0 < s) (hh : 0 < H)
    (room : (B+1)*B*H ≤ 2^B) (range : ∀ i, s ≤ L i ∧ L i ≤ H) :
    ∃ (w : ι → ℕ) (M : ℕ), 0 < M ∧ p.Coprime M ∧ M ≤ H*(B*s+2)^Fintype.card ι ∧
      (∀ i, L i ≤ w i ∧ (w i - L i)*s ≤ 2*L i ∧ w i ∣ M) ∧
      (∀ q : ℕ, q.Prime → q^(M.factorization q) ≤ B*(B*s+2)) := by
  obtain ⟨w,M,mp,cop,size,fit,_,dvd⟩ := simultaneous_dvd L hp hb hs hh room range
  exact ⟨w,M,mp,cop,size,fit,fun _ hq => smooth (by omega) mp dvd hq⟩

end ThinMatmul.SmoothOrders
