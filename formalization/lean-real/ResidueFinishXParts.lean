import ResidueFinishXNormal

/-! Produce the actual initial axes from the two integer orders. For
each prime in w, retain its exponent in both w and M. Repeating the
list does not require rerunning the factorization. -/
set_option autoImplicit false
set_option maxHeartbeats 700000
namespace ThinMatmul.IntegralAlgebra.Modular.Expr.Select.Numeric
open BudgetTransfer.Flat.Sweep.Trial SmoothOrders Cascade.Compile
variable {M w : ℕ}

def onePrice (M w : ℕ) := Digits.orderFee M + Digits.orderFee w + 3

def partsPrice (M w : ℕ) := listFee w + 2*(w+1) + (w+1)*onePrice M w

def expectedPart (hm : 0 < M) (hw : 0 < w) (dv : w ∣ M) (q : w.primeFactors) :=
  SmoothOrders.pick hm hw dv ⟨q.val,Nat.primeFactors_mono dv hm.ne' q.property⟩

private theorem order_ext {p q : Fourier.Order} (a : p.p = q.p) (b : p.a = q.a) :
    p = q := by cases p; cases q; simp_all

private theorem part_ext {p q : Part M} (a : p.q = q.q) (b : p.b = q.b) :
    p = q := by cases p; cases q; simp_all

def entry (hm : 0 < M) (hw : 0 < w) (dv : w ∣ M) (q : w.primeFactors) :
    Run (expectedPart hm hw dv q) (onePrice M w) := by
  let r : M.primeFactors := ⟨q.val,Nat.primeFactors_mono dv hm.ne' q.property⟩
  let x := Digits.exponent hm r
  let y := Digits.exponent hw q
  let o : Fourier.Order := ⟨q.val,x.out.1,(maximal r).prime,
    x.ok.symm ▸ show 0 < M.factorization r.val from (maximal r).pos⟩
  have ho : o = maximal r := order_ext rfl x.ok
  have he : y.out.1 ≤ o.a := by
    rw [ho,y.ok]
    exact (expectedPart hm hw dv q).le
  let p : Part M := ⟨o,ho.symm ▸ maximal_mem r,y.out.1,he⟩
  refine ⟨(p,x.out.2+y.out.2+8),part_ext ho y.ok,?_⟩
  have a := x.paid
  have b := y.paid
  dsimp only [onePrice,Digits.orderFee]
  omega

def entries (hm : 0 < M) (hw : 0 < w) (dv : w ∣ M) (qs : List w.primeFactors) :
    Run (qs.map (expectedPart hm hw dv)) (qs.length*onePrice M w) := by
  match qs with
  | [] => exact ⟨([],0),rfl,Nat.zero_le _⟩
  | q::qs =>
    let a := entry hm hw dv q
    let b := entries hm hw dv qs
    refine ⟨(a.out.1::b.out.1,a.out.2+b.out.2),by simp only [a.ok,b.ok,List.map_cons],?_⟩
    rw [List.length_cons,Nat.succ_mul,add_comm (_*_)]
    exact Nat.add_le_add a.paid b.paid

def parts (hm : 0 < M) (hw : 0 < w) (dv : w ∣ M) :
    Run (shortParts hm hw dv) (partsPrice M w) := by
  let a := factors w le_rfl
  have good : ∀ q ∈ a.out.1, q ∈ w.primeFactors := fun q h => (mem_marks w q).mp (a.ok ▸ h)
  let b := entries hm hw dv (Digits.tag a.out.1 good)
  have small : a.out.1.length ≤ w+1 := a.ok.symm ▸ short_marks w
  have len : (Digits.tag a.out.1 good).length ≤ w+1 := by simpa [Digits.tag] using small
  refine ⟨(b.out.1,a.out.2+2*a.out.1.length+b.out.2),?_,
    Nat.add_le_add (Nat.add_le_add a.paid (Nat.mul_le_mul_left _ small))
      (b.paid.trans (Nat.mul_le_mul_right _ len))⟩
  simp only [b.ok,Digits.tag_eq _ a.ok good]
  rfl

def copies (xs : List (Part M)) : ℕ → List (Part M)
  | 0 => []
  | t+1 => xs ++ copies xs t

theorem copies_length (xs : List (Part M)) (t : ℕ) :
    (copies xs t).length = t*xs.length := by
  induction t with
  | zero => simp [copies]
  | succ t ih => simp only [copies,List.length_append,ih,Nat.succ_mul,add_comm]

noncomputable def axes (hm : 0 < M) (xs : List (Part M)) : Axes hm :=
  xs.map fun p => (digit hm p).factor

theorem axes_copies (hm : 0 < M) (xs : List (Part M)) (t : ℕ) :
    axes hm (copies xs t) = PackedFourier.X.bundle (xs.map (digit hm)) t := by
  induction t with
  | zero => rfl
  | succ t ih =>
    rw [copies,PackedFourier.X.bundle,← ih]
    simp only [axes,List.map_append,Fourier.factors,List.map_map,Function.comp_def]

end ThinMatmul.IntegralAlgebra.Modular.Expr.Select.Numeric
