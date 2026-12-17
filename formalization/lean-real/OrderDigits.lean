import IntegralReservations

/-!
# Charging the actual Fourier digits

First cut the list of full prime powers at the largest transform
length. Each individual length then takes a prefix of this same
list. No prime power is split when forming either prefix.
-/
namespace ThinMatmul.SmoothOrders
open Nat Finset
variable {n B H p q s x : ℕ} {l : List ℕ} {ι : Type} [Fintype ι]

private def good (n : ℕ) (l : List ℕ) :=
  ∀ b ∈ l, n^2 ≤ b ∧ b ≤ n^4 ∧ b.primeFactors.card ≤ 1

private theorem full_size (hn : 2 ≤ n) (hp : p.Prime) (small : p ≤ n^4) :
    n^2 ≤ p ^ p.log (n^4) := by
  have h : 1 ≤ p.log (n^4) :=
    (Nat.le_log_iff_pow_le hp.one_lt (by positivity)).mpr (by simpa using small)
  have low : p ≤ p ^ p.log (n^4) := by simpa using Nat.pow_le_pow_right hp.pos h
  by_contra! lt
  have a := Nat.lt_pow_succ_log_self hp.one_lt (n^4)
  rw [pow_succ] at a
  have le := Nat.mul_le_mul lt.le (low.trans lt.le)
  rw [← pow_add] at le
  exact a.not_ge le

private theorem full_list (hp : p.Prime) (hn : 2 ≤ n)
    (room : (n^4+1)*n^4*H ≤ 2^(n^4)) :
    ∃ l : List ℕ, good n l ∧ H ≤ l.prod ∧ l.prod ∣ lcmUpto (n^4) ∧ p.Coprime l.prod := by
  let f (q : ℕ) := q ^ q.log (n^4)
  let S := (primesLE (n^4)).erase p
  have hb : 0 < n^4 := by positivity
  refine ⟨S.toList.map f,?_,?_⟩
  · intro b h
    obtain ⟨q,hq,rfl⟩ := List.mem_map.mp h
    obtain ⟨sm,pr⟩ := mem_primesLE.mp (mem_erase.mp (mem_toList.mp hq)).2
    have pos : 1 ≤ q.log (n^4) :=
      (Nat.le_log_iff_pow_le pr.one_lt hb.ne').mpr (by simpa using sm)
    refine ⟨full_size hn pr sm,Nat.pow_log_le_self q hb.ne',?_⟩
    unfold f
    rw [primeFactors_prime_pow (by omega) pr,card_singleton]
  rw [prod_map_toList]
  have h : lcmUpto (n^4) ≤ n^4*S.prod f ∧ S.prod f ∣ lcmUpto (n^4) := by
    rw [lcmUpto_eq_prod_pow_log]
    by_cases mem : p ∈ primesLE (n^4)
    · change (∏ q ∈ primesLE (n^4), f q) ≤ _ ∧ _ ∣ ∏ q ∈ primesLE (n^4), f q
      rw [← mul_prod_erase _ f mem]
      exact ⟨Nat.mul_le_mul_right _ (Nat.pow_log_le_self _ hb.ne'),dvd_mul_left _ _⟩
    · dsimp [S,f]
      rw [erase_eq_of_notMem mem]
      exact ⟨Nat.le_mul_of_pos_left _ hb,dvd_rfl⟩
  refine ⟨?_,h.2,?_⟩
  · apply Nat.le_of_mul_le_mul_left _ (Nat.mul_pos (Nat.succ_pos (n^4)) hb)
    rw [Nat.mul_assoc _ (n^4) (S.prod f)]
    exact room.trans ((Chebyshev.two_pow_le_mul_lcmUpto _).trans (Nat.mul_le_mul_left _ h.1))
  · apply Nat.Coprime.prod_right
    intro q hq
    obtain ⟨ne,mem⟩ := mem_erase.mp hq
    exact ((Nat.coprime_primes hp (mem_primesLE.mp mem).2).mpr ne.symm).pow_right _

private theorem cut (hn : 2 ≤ n) (hl : good n l) (hx : 0 < x) (big : x < l.prod*n^4) :
    ∃ a b : List ℕ, l = a ++ b ∧ a.prod ≤ x ∧ x < a.prod*n^4 := by
  induction l generalizing x with
  | nil => exact ⟨[],[],rfl,hx,big⟩
  | cons u l ih =>
    obtain ⟨lo,hi,_⟩ := hl u List.mem_cons_self
    have pos : 0 < u := lt_of_lt_of_le (by positivity : 0 < n^2) lo
    by_cases h : u ≤ x
    · have h₁ := (Nat.le_div_iff_mul_le pos).mpr (show 1*u ≤ x by simpa)
      have h₂ : x/u < l.prod*n^4 := by
        rw [Nat.div_lt_iff_lt_mul pos]
        rw [List.prod_cons] at big
        exact big.trans_eq (by ac_rfl)
      obtain ⟨a,b,e,f,g⟩ := ih (fun v hv => hl v (List.mem_cons_of_mem _ hv)) h₁ h₂
      refine ⟨u::a,b,by rw [List.cons_append,e],?_,?_⟩
      · rw [List.prod_cons,mul_comm]; exact (Nat.le_div_iff_mul_le pos).mp f
      · rw [List.prod_cons]
        exact ((Nat.div_lt_iff_lt_mul pos).mp g).trans_eq (by ac_rfl)
    · exact ⟨[],u::l,rfl,hx,by rw [List.prod_nil,one_mul]; omega⟩

private theorem count (hn : 2 ≤ n) (hl : good n l) :
    (n^2)^l.prod.primeFactors.card ≤ l.prod := by
  induction l with
  | nil => simp
  | cons u l ih =>
    obtain ⟨lo,_,h⟩ := hl u List.mem_cons_self
    have a := ih (fun v hv => hl v (List.mem_cons_of_mem _ hv))
    have pos : 0 < u := lt_of_lt_of_le (by positivity : 0 < n^2) lo
    have tl : 0 < l.prod := lt_of_lt_of_le (by positivity) a
    rw [List.prod_cons,primeFactors_mul pos.ne' tl.ne']
    refine (Nat.pow_le_pow_right (by positivity)
      ((card_union_le _ _).trans (Nat.add_le_add_right h _))).trans ?_
    rw [pow_add,pow_one]
    exact Nat.mul_le_mul lo a

theorem cardinal_power (x : ℕ) (hx : 0 < x) : 2^x.primeFactors.card ≤ x := by
  have le := Finset.prod_le_prod (s := x.primeFactors) (f := fun _ => 2) (g := id)
    (fun _ h => (mem_primeFactors.mp h).1.two_le)
  rw [Finset.prod_const] at le
  exact le.trans (Nat.le_of_dvd hx (prod_primeFactors_dvd x))

def digitBound (n L : ℕ) := Nat.log (n^2) L + Nat.log 2 (n^26+2)

private theorem one_order {L : ℕ} (hp : p.Prime) (hn : 2 ≤ n)
    (hl : good n l) (low : n^22 ≤ L) (big : L < l.prod*n^4) :
    ∃ w m : ℕ, 0 < m ∧ m ≤ n^26+2 ∧ p.Coprime m ∧
      L ≤ w ∧ w ≤ reservation n L ∧ w ∣ l.prod*m ∧
      w.primeFactors.card ≤ digitBound n L := by
  have hs : 0 < n^22 := by positivity
  have lt := (Nat.div_le_self L (n^22)).trans_lt big
  obtain ⟨a,b,e,sm,larg⟩ := cut hn hl
    ((Nat.le_div_iff_mul_le hs).mpr (show 1*n^22 ≤ L by simpa)) lt
  have keep : good n a := fun q hq => hl _ (e ▸ List.mem_append_left b hq)
  have size := count hn keep
  have ap : 0 < a.prod := lt_of_lt_of_le (by positivity) size
  have t := (Nat.div_lt_iff_lt_mul hs).mp larg
  rw [Nat.mul_assoc,← pow_add] at t
  obtain ⟨m,hm,cop,bound,lo,hi⟩ := multiplier hp ap t
  refine ⟨a.prod*m,m,hm,bound,cop,lo,fits_reservation hn ?_,?_,?_⟩
  · refine (Nat.mul_le_mul_right _ (show a.prod*m-L ≤ 2*a.prod by omega)).trans ?_
    rw [Nat.mul_assoc]
    exact Nat.mul_le_mul_left _ ((Nat.le_div_iff_mul_le hs).mp sm)
  · rw [e,List.prod_append]
    exact Nat.mul_dvd_mul_right (dvd_mul_right _ _) _
  · rw [primeFactors_mul ap.ne' hm.ne']
    apply (card_union_le _ _).trans
    unfold digitBound
    apply Nat.add_le_add
    · apply (Nat.le_log_iff_pow_le (show 1 < n^2 by nlinarith) (by omega)).mpr
      exact size.trans (sm.trans (Nat.div_le_self _ _))
    · apply (Nat.le_log_iff_pow_le (by decide) (by omega)).mpr
      exact (cardinal_power m hm).trans bound

theorem reserve_digits (L : ι → ℕ) (hp : p.Prime) (hn : 2 ≤ n) (hh : 0 < H)
    (room : (n^4+1)*n^4*H ≤ 2^(n^4)) (range : ∀ i, n^22 ≤ L i ∧ L i ≤ H) :
    ∃ (M : ℕ) (w : ι → ℕ), Reserved n H L p M w ∧
      ∀ i, (w i).primeFactors.card ≤ digitBound n (L i) := by
  classical
  obtain ⟨l,hl,large,dv,cp⟩ := full_list hp hn room
  have hb : 1 < n^4 := hn.trans (Nat.le_self_pow (by decide) n)
  obtain ⟨a,b,e,sm,big⟩ := cut hn hl hh
    (large.trans_lt (lt_mul_of_one_lt_right (hh.trans_le large) hb))
  have keep : good n a := fun q hq => hl _ (e ▸ List.mem_append_left b hq)
  have ap : 0 < a.prod := lt_of_lt_of_le (by positivity) (count hn keep)
  have sub : a.prod ∣ l.prod := by rw [e,List.prod_append]; exact dvd_mul_right _ _
  choose w m spec using fun i => one_order hp hn keep (range i).1 ((range i).2.trans_lt big)
  let M := univ.lcm w
  have div : M ∣ a.prod * ∏ i, m i := by
    apply Finset.lcm_dvd
    intro i hi
    exact (spec i).2.2.2.2.2.1.trans (mul_dvd_mul dvd_rfl (dvd_prod_of_mem m hi))
  have pos := Nat.mul_pos ap (show 0 < ∏ i, m i from prod_pos (fun i _ => (spec i).1))
  have mp : 0 < M := Nat.pos_of_dvd_of_pos div pos
  have factors : M ∣ lcmUpto (n^4) * lcmUpto (n^4*n^22+2) := by
    apply Finset.lcm_dvd
    intro i _
    apply (spec i).2.2.2.2.2.1.trans
    apply mul_dvd_mul (sub.trans dv)
    rw [← pow_add]
    exact Finset.dvd_lcm (f := id) (mem_Icc.mpr ⟨(spec i).1,(spec i).2.1⟩)
  refine ⟨M,w,⟨mp,?_,?_,?_,rfl,?_,?_⟩,fun i => (spec i).2.2.2.2.2.2⟩
  · exact ((cp.of_dvd_right sub).mul_right
      (Nat.Coprime.prod_right (fun i _ => (spec i).2.2.1))).of_dvd_right div
  · apply (Nat.le_of_dvd pos div).trans
    apply Nat.mul_le_mul sm
    simpa using (prod_le_prod (s := univ) (f := m) (g := fun _ => n^26+2)
      (fun i _ => (spec i).2.1))
  · exact fun i => ⟨(spec i).2.2.2.1,(spec i).2.2.2.2.1,Finset.dvd_lcm (mem_univ i)⟩
  · intro q hq h
    have top := prime_bound (by positivity : 0 < n^22) factors hq h
    rw [← pow_add] at top
    exact top
  · intro q hq
    have top := smooth (by omega) mp factors hq
    rw [← pow_add] at top
    exact top

theorem digits_weight {k L : ℕ} (base : 2^k ≤ n^2) (bits : n ≤ 2^k)
    (positive : 0 < L) :
    digitBound n L * k ≤ Nat.log 2 L + (26*k+2)*k := by
  have low : Nat.log (n^2) L * k ≤ Nat.log 2 L := by
    rw [mul_comm]
    apply (Nat.le_log_iff_pow_le (by decide) positive.ne').mpr
    rw [pow_mul]
    exact (Nat.pow_le_pow_left base _).trans (Nat.pow_log_le_self _ positive.ne')
  have high : Nat.log 2 (n^26+2) ≤ 26*k+2 := by
    have le : n^26 ≤ 2^(26*k) := by rw [mul_comm,pow_mul]; exact Nat.pow_le_pow_left bits _
    have a : n^26+2 < 2^(26*k+2) := by
      rw [pow_add]
      have : 0 < 2^(26*k) := by positivity
      omega
    exact (Nat.log_lt_of_lt_pow (by omega) a).le
  rw [digitBound,add_mul]
  exact Nat.add_le_add low (Nat.mul_le_mul_right _ high)

section
open ThinMatmul.Fourier
variable {M w : ℕ}

def shortParts (hm : 0 < M) (hw : 0 < w) (dv : w ∣ M) :=
  (w.primeFactors.attach.sort (· ≤ ·)).map fun q =>
    pick hm hw dv ⟨q.val,primeFactors_mono dv hm.ne' q.property⟩

theorem shortParts_spec (hm : 0 < M) (hw : 0 < w) (dv : w ∣ M) :
    Distinct (shortParts hm hw dv) ∧
    ((shortParts hm hw dv).map Fourier.Part.size).prod = w ∧
    (shortParts hm hw dv).length = w.primeFactors.card ∧
    ∀ a ∈ shortParts hm hw dv, 1 < a.size := by
  unfold shortParts
  refine ⟨?_,?_,by simp,?_⟩
  · rw [Distinct,List.pairwise_map]
    exact (List.nodup_iff_pairwise_ne.mp (Finset.sort_nodup _ _)).imp
      (fun {i j} h eq => h (Subtype.ext eq))
  · rw [List.map_map]
    refine (List.Perm.prod_eq ((Finset.sort_perm_toList _ _).map _)).trans ?_
    rw [Finset.prod_map_toList]
    exact (Finset.prod_attach w.primeFactors (fun q => q ^ w.factorization q)).trans
      (Nat.prod_primeFactors_pow_factorization hw.ne').symm
  · intro a ha
    obtain ⟨q,_,rfl⟩ := List.mem_map.mp ha
    obtain ⟨pr,dv',_⟩ := mem_primeFactors.mp q.property
    exact Nat.one_lt_pow (pr.factorization_pos_of_dvd hw.ne' dv').ne' pr.one_lt

end

theorem ell_bounds (hn : 2 ≤ n) :
    let k := (n-1).log2+1
    n ≤ 2^k ∧ 2^k ≤ n^2 := by
  constructor
  · have := Nat.lt_log2_self (n:=n-1)
    omega
  · rw [pow_succ]
    have low := Nat.log2_self_le (n := n-1) (by omega)
    rw [pow_two]
    exact Nat.mul_le_mul (low.trans (Nat.sub_le _ _)) hn

/-- One family supplies all characteristics, the logarithmic
transform digit count and a bounded integer Bézout combination. -/
theorem digit_reservations (L : ι → ℕ) (hn : 2 ≤ n) (hh : 0 < H)
    (room : (n^4+1)*n^4*H ≤ 2^(n^4)) (range : ∀ i, n^22 ≤ L i ∧ L i ≤ H) :
    let P := choices n
    let U := bound ι n H
    let k := (n-1).log2+1
    ∃ (m : P → ℕ) (w : P → ι → ℕ),
      (∀ j, Reserved n H L j.val (m j) (w j)) ∧
      (∀ j i, (w j i).primeFactors.card*k ≤ Nat.log 2 (L i)+(26*k+2)*k) ∧
      ∀ (e : P → ℕ) (E : ℕ), (∀ j, e j ≤ E) →
        ∃ c : P → ℤ, (∑ j, ((m j ^ e j : ℕ):ℤ)*c j = 1) ∧
          ∀ j, (c j).natAbs ≤ U^E + 1 + P.card*(U^E*U^E) := by
  classical
  intro P U k
  let j₀ : P := ⟨2,mem_primesLE.mpr ⟨by omega,prime_two⟩⟩
  choose m w spec length using fun j : P =>
    reserve_digits L (mem_primesLE.mp j.property).2 hn hh room range
  refine ⟨m,w,spec,?_,?_⟩
  · intro j i
    have pos := (show 0 < n^22 by positivity).trans_le (range i).1
    exact (Nat.mul_le_mul_right k (length j i)).trans
      (digits_weight (ell_bounds hn).2 (ell_bounds hn).1 pos)
  · intro e E he
    have pos : 0 < U := (spec j₀).1.trans_le (spec j₀).2.2.1
    have escape (q : ℕ) (hq : q.Prime) : ∃ j : P, ¬ q ∣ m j ^ e j := by
      by_cases mem : q ≤ n^26+2
      · let j : P := ⟨q,mem_primesLE.mpr ⟨mem,hq⟩⟩
        exact ⟨j,hq.coprime_iff_not_dvd.mp ((spec j).2.1.pow_right _)⟩
      · exact ⟨j₀,fun hd => mem ((spec j₀).2.2.2.2.2.1 q hq (hq.dvd_of_dvd_pow hd))⟩
    simpa using bounded_coefficients (D := U^E) (fun j => m j ^ e j) j₀
      (fun j => ⟨Nat.pow_pos (spec j).1,(Nat.pow_le_pow_left (spec j).2.2.1 _).trans
        (Nat.pow_le_pow_right pos (he j))⟩) escape

end ThinMatmul.SmoothOrders
