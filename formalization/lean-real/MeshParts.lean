import MeshTwiddle

/-! Compute the parts of a short order without a factorization oracle.
The trial divisor scan is reused to recover the ambient and local
exponents of every surviving prime. -/
set_option autoImplicit false
set_option maxHeartbeats 1400000
set_option maxRecDepth 5600
set_option cleanup.letToHave false
namespace ThinMatmul.Aspect.Mesh.Trace
open IntegralAlgebra SmoothOrders
open BudgetTransfer.Flat.Sweep.Trial
open Cascade.Compile (Poly)
variable {m w N : ℕ} (hm : 0 < m) (hw : 0 < w) (dv : w ∣ m)

def extend (q : w.primeFactors) : m.primeFactors :=
  ⟨q.val,Nat.primeFactors_mono dv hm.ne' q.property⟩

def readPart (q : w.primeFactors) :
    Run (pick hm hw dv (extend hm dv q)) (Digits.orderFee m + Digits.orderFee w) := by
  let p := extend hm dv q
  let a := Digits.exponent hm p
  let b := Digits.exponent hw q
  let o : Fourier.Order := ⟨p.val,a.out.1,(maximal p).prime,
    a.ok.symm ▸ show 0 < m.factorization p.val from (maximal p).pos⟩
  have eq : o = maximal p := by
    dsimp only [o,maximal]
    congr 1
    exact a.ok
  let z : IntegralAlgebra.Part m := ⟨o,eq.symm ▸ maximal_mem p,b.out.1, by
    rw [eq,b.ok]
    exact (pick hm hw dv p).le⟩
  refine ⟨(z,a.out.2+4+(b.out.2+4)),?_,
    Nat.add_le_add (Nat.add_le_add_right a.paid 4) (Nat.add_le_add_right b.paid 4)⟩
  dsimp only [z]
  simp only [pick,eq,b.ok]
  rfl

def shortRead (qs : List w.primeFactors) :
    Run (qs.map fun q => pick hm hw dv (extend hm dv q))
      (qs.length*(Digits.orderFee m + Digits.orderFee w)) := by
  match qs with
  | [] => exact ⟨([],0),rfl,Nat.zero_le _⟩
  | q::qs =>
    let a := readPart hm hw dv q
    let b := shortRead qs
    refine ⟨(a.out.1::b.out.1,a.out.2+b.out.2),?_,?_⟩
    · simp only [a.ok,b.ok,List.map_cons]
    · rw [List.length_cons,Nat.succ_mul,Nat.add_comm (qs.length*_)]
      exact Nat.add_le_add a.paid b.paid

def partFee (m w : ℕ) :=
  listFee w + 2*(w+1) + (w+1)*(Digits.orderFee m+Digits.orderFee w)

def partsRead : Run (shortParts hm hw dv) (partFee m w) := by
  let a := factors w le_rfl
  have good : ∀ q ∈ a.out.1, q ∈ w.primeFactors :=
    fun q h => (mem_marks _ _).mp (a.ok ▸ h)
  let b := shortRead hm hw dv (Digits.tag a.out.1 good)
  refine ⟨(b.out.1,a.out.2 + 2*a.out.1.length + b.out.2),?_,?_⟩
  · rw [b.ok,Digits.tag_eq _ a.ok good]
    rfl
  have l : a.out.1.length ≤ w+1 := a.ok.symm ▸ short_marks w
  exact Nat.add_le_add (Nat.add_le_add a.paid (Nat.mul_le_mul_left 2 l))
    (b.paid.trans (Nat.mul_le_mul_right _ (by simpa [Digits.tag] using l)))

def readAll (w : ℕ) (low : w ≤ N) (small : m ≤ N) :
    Run (compactParts hm w) (unitCost N + divCost N + partFee m w) := by
  let check := divides w m low small
  by_cases e : 0 < w ∧ check.out.1 = true
  · have h : 0 < w ∧ w ∣ m := by simpa [check.ok] using e
    let a := partsRead hm h.1 h.2
    refine ⟨(a.out.1,unitCost N + check.out.2 + a.out.2),?_,
      Nat.add_le_add (Nat.add_le_add_left check.paid _) a.paid⟩
    simp only [a.ok,compactParts,dite_eq_left h]
  have h : ¬(0 < w ∧ w ∣ m) := by simpa [check.ok] using e
  exact ⟨([],unitCost N + check.out.2),by simp [compactParts,h],
    (Nat.add_le_add_left check.paid _).trans (Nat.le_add_right _ _)⟩

def readLimit (N : ℕ) :=
  unitCost N + divCost N + partFee N N

theorem readAll_le (w : ℕ) (low : w ≤ N) (small : m ≤ N) :
    (readAll hm w low small).out.2 ≤ readLimit N := by
  refine (readAll hm w low small).paid.trans ?_
  unfold readLimit partFee Digits.orderFee listFee primeFee powFee divCost unitCost
  gcongr

theorem readLimit_poly : Poly readLimit := by
  have x := Poly.linear
  have a := x.add (Poly.constant 1)
  have b := x.add (Poly.constant 2)
  have unit := (Poly.constant 32).mul (((b.mul b).add x).add (Poly.constant 2))
  have dvd := (a.mul (unit.add (Poly.constant 2))).add (Poly.constant 1)
  have prime := (x.mul ((dvd.add unit).add (Poly.constant 2))).add unit
  have list := a.mul ((((prime.add dvd).add (Poly.constant 1)).add unit).add (Poly.constant 4))
  have pow := (x.mul unit).add (Poly.constant 1)
  have ord := (x.mul (((pow.add dvd).add (Poly.constant 2)).add (Poly.constant 4))).add (Poly.constant 4)
  exact (unit.add dvd).add ((list.add ((Poly.constant 2).mul a)).add (a.mul (ord.add ord)))

end ThinMatmul.Aspect.Mesh.Trace
