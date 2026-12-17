import SeedTemplate

/-! Every scan here uses the actual arithmetic filters on the common
multiple and the individual padding lengths. We count candidate tests,
including all unsuccessful ones and all possible final padding lookups. -/
set_option autoImplicit false
set_option maxHeartbeats 400000
set_option exponentiation.threshold 3000
namespace ThinMatmul.BudgetTransfer.Flat.Sweep
open ShortListScale SmoothOrders SingleRun Population Cascade.Compile
variable {n d M N : ℕ} {ι : Type} [Fintype ι]

/-- Evaluate each test exactly once, keeping the last success. -/
def scan (f : ℕ → Bool × ℕ) : ℕ → ℕ × ℕ
  | 0 => (0,0)
  | h+1 =>
    let done := scan f h
    let test := f (h+1)
    (if test.1 then h+1 else done.1,done.2+test.2)

theorem winner (f : ℕ → Bool × ℕ) (m : ℕ) :
    (scan f m).1 = Nat.findGreatest (fun i => (f i).1 = true) m := by
  induction m with
  | zero => rfl
  | succ m ih => rw [scan,Nat.findGreatest_succ];simp only [ih]

theorem bill (f : ℕ → Bool × ℕ) (m k : ℕ) (h : ∀ i ≤ m, (f i).2 ≤ k) :
    (scan f m).2 ≤ m*k := by
  induction m with
  | zero => simp [scan]
  | succ m ih =>
    rw [scan,Nat.succ_mul]
    exact Nat.add_le_add (ih (fun i hi => h i (by omega))) (h _ le_rfl)

def inspect (L : ι → ℕ) (n p m : ℕ) : Bool × ℕ :=
  (Select.accepts L n p m, 1 + Fintype.card ι*m)

def issue (L : ι → ℕ) (n H p : ℕ) : ℕ × ℕ :=
  let result := scan (inspect L n p) (bound ι n H)
  let w := fun i => Select.order n result.1 (L i)
  (Finset.univ.lcm w,result.2 + Fintype.card ι*result.1)

theorem issue_eq (L : ι → ℕ) (n H p : ℕ) :
    (issue L n H p).1 = Select.modulus L n H p := by
  simp only [issue,winner];rfl

def rate (T B : ℕ) := B*(1+T*B)+T*B

theorem issue_cost (L : ι → ℕ) (n H p : ℕ) :
    (issue L n H p).2 ≤ rate (Fintype.card ι) (bound ι n H) := by
  refine Nat.add_le_add (bill _ _ _ (fun i hi => ?_)) ?_
  · exact Nat.add_le_add_left (Nat.mul_le_mul_left _ hi) _
  · rw [winner]
    exact Nat.mul_le_mul_left _ (Nat.findGreatest_le _)

theorem room (hn : 513 ≤ n) (hd : Φ n ≤ d) (guard : 2^(n*d) ≤ N) :
    n ≤ N ∧ 2^commonBits n ≤ N^2456 := by
  have p := (parameters hn hd).positive.1
  have sd := (parameters hn hd).large.trans hd
  have high := (BlockVariance.parameters hn).2.2.trans sd
  have lo := (BlockVariance.parameters hn).2.1.trans high
  refine ⟨(Nat.le_mul_of_pos_right n (p.trans_le sd)).trans (Nat.lt_two_pow_self.le.trans guard),?_⟩
  refine le_trans ?_ (Nat.pow_le_pow_left guard _)
  rw [← pow_mul,mul_comm (n*d),← mul_assoc]
  exact Nat.pow_le_pow_right (by decide) (Nat.mul_le_mul_left _ lo)

def cost (a : Three n d M) :=
  ((primes n).entries.map fun p =>
    (issue (lengthAt n a.lists) n (2^maxBits n) p.val).2).sum

def ceiling (N : ℕ) := (N^26+3)*rate (52*N*N) (N^2456)

theorem orders (a : Three n d M) (hn : 513 ≤ n) (hm : M^2 ≤ n)
    (hd : Φ n ≤ d) (hu : d ≤ n^5) (guard : 2^(n*d) ≤ N) :
    cost a ≤ ceiling N := by
  obtain ⟨small,top⟩ := room hn hd guard
  have lo : n*r n*ell n ≤ d := by rw [Nat.mul_assoc]; exact hd
  have count := distinct_lengths (gs:=a.lists) hn (convolution n) fun _ hs =>
    (transform_cap a hn hm lo hu hs).2
  have bits := (common_bound count).trans top
  have ell_le : ell n ≤ n := by have := ell_small (show 257 ≤ n by omega); omega
  have le : (needed n a.lists).card ≤ 52*N*N := by
    exact count.trans (Nat.mul_le_mul (Nat.mul_le_mul_left 52 small) (ell_le.trans small))
  have num : (primes n).entries.length ≤ N^26+3 := by
    simp only [primes,IntegralPlain.indices,Finset.length_sort,Finset.card_univ,Fintype.card_coe]
    rw [SmoothOrders.choices,Nat.primesLE_eq_filter_range]
    refine (Finset.card_filter_le _ _).trans ?_
    rw [Finset.card_range]
    exact Nat.add_le_add_right (Nat.pow_le_pow_left small 26) 3
  unfold cost
  refine (sum_bounded (primes n).entries _ (fun p _ =>
    issue_cost (lengthAt n a.lists) n (2^maxBits n) p.val)).trans ?_
  rw [Fintype.card_coe]
  have prod := Nat.mul_le_mul le bits
  exact Nat.mul_le_mul num (Nat.add_le_add
    (Nat.mul_le_mul bits (Nat.add_le_add_left prod 1)) prod)

theorem polynomial : Poly ceiling := by
  have a := Poly.linear
  have t := ((Poly.constant 52).mul a).mul a
  have b := a.power 2456
  exact ((a.power 26).add (Poly.constant 3)).mul
    ((b.mul ((Poly.constant 1).add (t.mul b))).add (t.mul b))

end ThinMatmul.BudgetTransfer.Flat.Sweep
