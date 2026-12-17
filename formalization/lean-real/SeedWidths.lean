import SeedMeter

/-! Common-order arithmetic at retained depths. Both rejected multiples
and the final coefficient rings have at most five powers of the area.
At a growing scale the same conclusion holds with any positive power. -/
set_option autoImplicit false
set_option maxHeartbeats 500000
namespace ThinMatmul.BudgetTransfer.Flat.Sweep
open SmoothOrders SingleRun ShortListScale Population IntegralAlgebra
variable {n N p : ℕ}

theorem short (hn : 513 ≤ n) (i : PageIndex n N) : commonBits n ≤ 2456*depth i := by
  have a : n*ell n^2 ≤ depth i :=
    (Nat.mul_le_mul_left _ (BlockVariance.parameters hn).2.1).trans (depthIndex i).property
  rw [commonBits,mul_assoc]
  exact Nat.mul_le_mul_left _ a

theorem short_power (hn : 513 ≤ n) (i : PageIndex n N) (h : 2456*p ≤ n) :
    (2^commonBits n)^p ≤ 8*N := by
  rw [← pow_mul]
  apply le_trans _ (page_budget hn i)
  refine Nat.pow_le_pow_right (by decide) ((Nat.mul_le_mul_right _ (short hn i)).trans ?_)
  rw [Nat.mul_right_comm]
  exact Nat.mul_le_mul_right _ h

theorem fifth (hn : 513 ≤ n) (i : PageIndex n N) :
    2^commonBits n ≤ (8*N)^5 := by
  refine le_trans ?_ (Nat.pow_le_pow_left (page_budget hn i) 5)
  rw [← pow_mul,mul_comm (n*depth i),← mul_assoc]
  exact Nat.pow_le_pow_right (by decide)
    ((short hn i).trans (Nat.mul_le_mul_right _ (by omega)))

theorem tested (hn : 513 ≤ n) (i : PageIndex n N) (j : Fin (n+1)) :
    let a := script hn (depth i) j
    let L := lengthAt n a.lists
    let H := 2^maxBits n
    let cap := (8*N)^5
    bound (needed n a.lists) n H ≤ cap ∧
    (∀ m : ℕ, 0 < m → m ≤ bound (needed n a.lists) n H →
      (∀ z, Select.order n m (L z) ≤ cap) ∧ ∀ q, q^(m.factorization q) ≤ cap) ∧
    (∀ z, reservation n (L z) ≤ 2*cap) ∧
    ∀ b : choices n,
      let r := (metadata hn (depth i) p j).modulus b
      0 < r ∧ r ≤ cap ∧ Fourier.rank (SmoothOrders.orders r) ≤ cap ∧
        ∀ zs : Finset (needed n a.lists),
          zs.lcm (Select.padding L n H b) ≤ cap := by
  intro a L H cap
  have hd : n*r n*ell n ≤ depth i := by rw [mul_assoc];exact (depthIndex i).property
  have hu := Nat.le_of_lt_succ (depthIndex i).val.isLt
  have count := distinct_lengths (gs:=a.lists) hn (convolution n) fun _ hs =>
    (transform_cap a hn (by simp) hd hu hs).2
  have high : bound (needed n a.lists) n H ≤ cap := (common_bound count).trans (fifth hn i)
  obtain ⟨spec,small,_⟩ := order_code a hn (by simp) hd hu
  refine ⟨high,?_,?_,?_⟩
  · intro m pm lim
    have bd := lim.trans high
    exact ⟨fun _ => (Nat.findGreatest_le _).trans bd,fun q => (Nat.ordProj_le q pm.ne').trans bd⟩
  · intro z
    let b : choices n := ⟨2,Nat.mem_primesLE.mpr ⟨by omega,Nat.prime_two⟩⟩
    have e := (spec b).2.2.2.1 z
    have k := e.1.trans ((Nat.le_of_dvd (spec b).1 e.2.2).trans ((small b).trans (fifth hn i)))
    rw [reservation,two_mul]
    exact Nat.add_le_add k ((Nat.div_le_self ..).trans k)
  intro b
  simp only [metadata,Header.modulus,get_record]
  have cap' := (small b).trans (fifth hn i)
  refine ⟨(spec b).1,cap',(rank_bound (spec b).1).trans cap',?_⟩
  intro zs
  exact (Nat.le_of_dvd (spec b).1 (Finset.lcm_dvd (fun z _ => ((spec b).2.2.2.1 z).2.2))).trans cap'

end ThinMatmul.BudgetTransfer.Flat.Sweep
