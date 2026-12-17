import TrialPrime
import TrialPower

/-! Produce the tower's exact order list by trial division and bounded
power scans. Natural trial order is already the chosen increasing order.
All certificate fields and the comparison to the specification erase. -/
set_option autoImplicit false
set_option maxHeartbeats 700000
namespace ThinMatmul.IntegralAlgebra.Digits
open BudgetTransfer.Flat.Sweep.Trial SmoothOrders Cascade.Compile
open Fourier (Order)
variable {M : ℕ}

def orderFee (M : ℕ) := M*(powFee M+divCost M+2+4)+4
def factorPrice (M : ℕ) := listFee M + 2*(M+1) + (M+1)*orderFee M

def exponent (hm : 0 < M) (q : M.primeFactors) :
    Run (M.factorization q.val) (M*(powFee M+divCost M+2+4)) := by
  obtain ⟨prime,dvd,_⟩ := Nat.mem_primeFactors.mp q.property
  let f := fun i => decide (q.val^i ∣ M)
  have bd : M.factorization q.val ≤ M :=
    (Nat.le_mul_of_pos_left _ prime.pos).trans Nat.mul_factorization_le
  have eq : Nat.findGreatest (fun i => f i = true) M = M.factorization q.val := by
    refine best f bd (fun _ => decide_eq_true (Nat.ordProj_dvd _ _)) ?_
    exact fun i _ e => (prime.pow_dvd_iff_le_factorization hm.ne').mp (of_decide_eq_true e)
  exact (Run.greatest M f (t:=powFee M+divCost M+2)
    (fun i hi => modPower q.val M i (Nat.le_of_dvd hm dvd) le_rfl hi hm)).cast eq

private theorem order_ext {p q : Order} (a : p.p = q.p) (b : p.a = q.a) : p = q := by
  cases p
  cases q
  simp_all

def powers (hm : 0 < M) (qs : List M.primeFactors) :
    Run (qs.map maximal) (qs.length * orderFee M) := by
  match qs with
  | [] => exact ⟨([],0),rfl,Nat.zero_le _⟩
  | q::qs =>
    let a := exponent hm q
    let r := powers hm qs
    let p : Order := ⟨q.val,a.out.1,(maximal q).prime,
      a.ok.symm ▸ show 0 < M.factorization q.val from (maximal q).pos⟩
    refine ⟨(p::r.out.1,a.out.2+r.out.2+4),?_,?_⟩
    · have e : p = maximal q := order_ext rfl a.ok
      simp only [e,r.ok,List.map_cons]
    · have := a.paid; have := r.paid
      dsimp only
      rw [List.length_cons,Nat.succ_mul]
      unfold orderFee at *
      omega

def tag (xs : List ℕ) (h : ∀ q ∈ xs, q ∈ M.primeFactors) : List M.primeFactors :=
  xs.attach.map fun q => ⟨q.val,h _ q.property⟩

theorem tag_eq (xs : List ℕ) (h : xs = marks M) (good : ∀ q ∈ xs, q ∈ M.primeFactors) :
    tag xs good = M.primeFactors.attach.sort (· ≤ ·) := by
  have img : (tag xs good).map Subtype.val = xs := by simp [tag]
  have nd : (tag xs good).Nodup := by
    apply List.Nodup.of_map Subtype.val
    rw [img,h]
    exact List.Nodup.filter _ List.nodup_range
  have eq : (tag xs good).Perm (M.primeFactors.attach.sort (· ≤ ·)) := by
    refine List.perm_ext_iff_of_nodup nd (Finset.sort_nodup _ _) |>.mpr ?_
    intro p
    have hp : p.val ∈ (tag xs good).map Subtype.val := by
      rw [img,h,mem_marks]
      exact p.property
    obtain ⟨q,hq,e⟩ := List.mem_map.mp hp
    rw [show p = q from Subtype.ext e.symm]
    exact iff_of_true hq ((Finset.mem_sort _).mpr (Finset.mem_attach _ _))
  refine eq.eq_of_pairwise' ?_ (Finset.pairwise_sort _ _)
  have ord : ((tag xs good).map Subtype.val).Pairwise (· ≤ ·) := by
    rw [img,h,marks]
    exact (List.pairwise_lt_range.filter _).imp (fun x => le_of_lt x)
  have le := List.pairwise_map.mp ord
  exact le

/-- The raw candidate scan is already ordered, so no sorting or search
for a permutation of the factors is needed. -/
def factor (M : ℕ) (hm : 0 < M) : Run (orders M) (factorPrice M) := by
  let a := factors M le_rfl
  have good : ∀ q ∈ a.out.1, q ∈ M.primeFactors := fun q h =>
    (mem_marks M q).mp (a.ok ▸ h)
  let z := powers hm (tag a.out.1 good)
  refine ⟨(z.out.1,a.out.2 + 2*a.out.1.length + z.out.2),?_,?_⟩
  · simp only [z.ok,tag_eq _ a.ok good,orders]
  · have size : a.out.1.length ≤ M+1 := a.ok.symm ▸ short_marks M
    have tags : (tag a.out.1 good).length ≤ M+1 := by simpa [tag] using size
    exact Nat.add_le_add (Nat.add_le_add a.paid (Nat.mul_le_mul_left _ size))
      (z.paid.trans (Nat.mul_le_mul_right _ tags))

theorem factorPrice_poly {f : ℕ → ℕ} (h : Poly f) : Poly (fun i => factorPrice (f i)) := by
  have c := Poly.constant
  have a := h.add (c 1)
  have b := h.add (c 2)
  have unit := (c 32).mul (((b.mul b).add h).add (c 2))
  have dvd := (a.mul (unit.add (c 2))).add (c 1)
  have prime := (h.mul ((dvd.add unit).add (c 2))).add unit
  have list := a.mul ((((prime.add dvd).add (c 1)).add unit).add (c 4))
  have pow := (h.mul unit).add (c 1)
  have ord := (h.mul (((pow.add dvd).add (c 2)).add (c 4))).add (c 4)
  exact (list.add ((c 2).mul a)).add (a.mul ord)

theorem factor_spec (hm : 0 < M) : (factor M hm).out.1 = orders M ∧
    (factor M hm).out.2 ≤ factorPrice M := ⟨(factor M hm).ok,(factor M hm).paid⟩

theorem trivial_factor : (factor 1 (by decide)).out.1 = [] := by
  rw [(factor 1 (by decide)).ok]
  apply List.length_eq_zero_iff.mp
  simp [orders,Finset.length_sort]

end ThinMatmul.IntegralAlgebra.Digits
