import Mathlib.Analysis.SpecialFunctions.Log.Base
import ThinMatmul.SingleRunScale
import ThinMatmul.BlockVariance
import ThinMatmul.GroupedRectCombineMaps

/-!
# From the integral budgets to the fixed width short list

Use binary logarithms throughout. The input below is the case ρ = 1/2 and
M = 0 of the integral short list, with one common constant in all its upper
bounds. The choice of the integer n precedes L and the coefficient field.
-/
namespace ThinMatmul.ShortListScale
open Real Filter
open Population (ell r ell_pos mesh_size)
open BlockVariance (sigma)
open IntegralList GroupedCopies GroupedRect.Combine
universe u
noncomputable section

def Φ (n : ℕ) := n*sigma n
def scale (n : ℕ) : ℝ := (sigma n : ℝ)*ell n
def saving (n : ℕ) : ℝ := 1/(4*(n:ℝ)^3)
def size (η L : ℝ) (n : ℕ) := ⌊(1-η)*logb 2 L/n⌋₊

variable {n q : ℕ} {A η L : ℝ}

theorem scale_one (hn : 513 ≤ n) : 1 ≤ scale n := by
  have h := (BlockVariance.parameters hn).1
  have b := Nat.mul_pos (show 0 < sigma n by omega) (ell_pos n)
  unfold scale
  exact_mod_cast (show 1 ≤ sigma n * ell n from b)

theorem choose_n (start : ℕ) (hη : 0 < η) :
    ∃ n : ℕ, start ≤ n ∧ 513 ≤ n ∧ 8*A*scale n ≤ η*n := by
  obtain ⟨D,hD⟩ := exists_nat_gt (256*A^2/η^2)
  obtain ⟨N,hN⟩ := SingleRun.eventual_polylog D
  let n := max N (max start 513)
  have hn : 513 ≤ n := by unfold n; omega
  have small : D*ell n^4 ≤ n :=
    le_trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (ell_pos n) (by decide : 4 ≤ 18)))
      (hN n (by unfold n; omega))
  have small' : (D:ℝ)*(ell n:ℝ)^4 ≤ n := by exact_mod_cast small
  have hD' := (div_lt_iff₀ (by positivity : 0 < η^2)).mp hD
  have rr : (r n:ℝ)^2 ≤ 4*n := by
    rw [sq]
    exact_mod_cast (mesh_size (by omega : 257 ≤ n)).2.2
  refine ⟨n,by unfold n; omega,hn,?_⟩
  apply le_of_sq_le_sq _ (by positivity)
  calc
    _ = 64*A^2*(r n:ℝ)^2*(ell n:ℝ)^4 := by
      unfold scale sigma
      push_cast
      ring
    _ ≤ 64*A^2*(4*n)*(ell n:ℝ)^4 :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left rr (by positivity)) (by positivity)
    _ = (256*A^2)*(ell n:ℝ)^4*n := by ring
    _ ≤ ((D:ℝ)*η^2)*(ell n:ℝ)^4*n := by
      exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hD'.le
        (by positivity)) (by positivity)
    _ = (D*(ell n:ℝ)^4)*η^2*n := by ring
    _ ≤ (n:ℝ)*η^2*n :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right small' (by positivity)) (by positivity)
    _ = _ := by ring

/-- These inequalities suffice for the effects of the floor and the
constant in the extra-list estimate. -/
def threshold (A η : ℝ) (n : ℕ) :=
  max (4*n/η) (4*n*(1+(Φ n:ℝ)+A*Φ n*(n:ℝ)^2))

structure Rates (n q : ℕ) (A η x : ℝ) : Prop where
  lower : Φ n ≤ q
  upper : (q:ℝ) ≤ x
  side : n*(q:ℝ)+A*q+A*q*scale n/2 ≤ x
  width : x*(1/2-η) ≤ n*(q:ℝ)/2-A*q
  work : A*q ≤ x*η
  extra : A*Φ n-q/(n:ℝ)^2 ≤ x*(-saving n)

theorem rates (hn : 513 ≤ n) (hA : 0 ≤ A) (hη : 0 < η) (half : η < 1/2)
    (small : 8*A*scale n ≤ η*n) (large : threshold A η n ≤ logb 2 L) :
    Rates n (size η L n) A η (logb 2 L) := by
  let x := logb 2 L
  let q := size η L n
  have pos : (1:ℝ) ≤ n := by exact_mod_cast (show 1 ≤ n by omega)
  have hn' : (0:ℝ) < n := by linarith
  have h₁ : 4*n ≤ x*η := (div_le_iff₀ hη).mp ((le_max_left _ _).trans large)
  have h₂ : 4*n*(1+(Φ n:ℝ)+A*Φ n*(n:ℝ)^2) ≤ x := (le_max_right _ _).trans large
  have x0 : 0 ≤ x := le_trans (by positivity : (0:ℝ) ≤ 4*n/η) ((le_max_left _ _).trans large)
  have h₃ : 0 ≤ A*(Φ n:ℝ)*(n:ℝ)^3 := by positivity
  have h₄ : 0 ≤ (n:ℝ)*(Φ n:ℝ) := by positivity
  have nn : 0 ≤ (1-η)*x/n := div_nonneg
    (mul_nonneg (by linarith) x0) hn'.le
  have hi : (q:ℝ)*n ≤ (1-η)*x := (le_div_iff₀ hn').mp (Nat.floor_le nn)
  have lo : (1-η)*x < ((q:ℝ)+1)*n := (div_lt_iff₀ hn').mp (Nat.lt_floor_add_one _)
  have hi' : (q:ℝ)*n ≤ x := by linarith [mul_nonneg hη.le x0]
  have lo' : x/2 - n ≤ (q:ℝ)*n := by linarith [mul_le_mul_of_nonneg_right half.le x0]
  have coeff : 8*A*q*scale n ≤ x*η := by
    linarith only [mul_le_mul_of_nonneg_right small (Nat.cast_nonneg q),
      mul_le_mul_of_nonneg_left hi' hη.le]
  have work : 8*A*q ≤ x*η := (le_mul_of_one_le_right (by positivity) (scale_one hn)).trans coeff
  refine ⟨?_,?_,?_,?_,?_,?_⟩
  · have z : (Φ n:ℝ) ≤ q := by
      apply le_of_mul_le_mul_right _ hn'
      linarith only [lo',h₂,h₃,h₄,hn']
    exact_mod_cast z
  · exact (le_mul_of_one_le_right (Nat.cast_nonneg q) pos).trans hi'
  · change n*(q:ℝ)+A*q+A*q*scale n/2 ≤ x
    linarith only [hi,work,coeff,mul_nonneg hη.le x0]
  · change x*(1/2-η) ≤ n*(q:ℝ)/2-A*q
    linarith only [h₁,lo,work,hn']
  · change A*q ≤ x*η
    linarith only [work,mul_nonneg hη.le x0]
  · change A*Φ n-q/(n:ℝ)^2 ≤ x*(-(1/(4*(n:ℝ)^3)))
    field_simp
    linarith only [h₂,h₄,lo']


/-- The first-input pool consists of all m entries and the e rows of list.extra.
The product wires select rows of this pool by list.choose. -/
structure Formula where
  I : ℕ
  x : ℕ
  y : ℕ
  k : ℕ
  t : ℕ
  e : ℕ
  list : ListForm ℤ (Target I x y k) t e

local instance (i x y k : ℕ) : DecidableEq (Target i x y k).X :=
  inferInstanceAs (DecidableEq (GroupedRect.Combine.Block i x y))

namespace Formula
variable (F : Formula)

def m := F.I * F.x * F.y

def reduce (K : Type u) [Field K] := F.list.rescale (integers K) 1

def Valid := F.list.multiple id 1

theorem field (ok : F.Valid) (K : Type u) [Field K] :
    (F.reduce K).multiple (integers K).map 1 :=
  F.list.cancel (integers K) 1 1 (by rw [(integers K).one,one_mul]) ok

end Formula

/-- Only the upper bounds for I and the sides, and the lower bound for
k, are needed from the symmetric specialization of the integral lemma. -/
structure Budget (n q : ℕ) (A : ℝ) (F : Formula) : Prop where
  valid : F.Valid
  copies : 0 < F.I
  nonempty : 0 < F.k
  fits : F.k ≤ min F.x F.y
  multiplicity : logb 2 F.I ≤ A*q*scale n
  rows : logb 2 F.x ≤ n*(q:ℝ)+A*q
  cols : logb 2 F.y ≤ n*(q:ℝ)+A*q
  width : n*(q:ℝ)/2-A*q ≤ logb 2 F.k
  products : (F.t:ℝ) ≤ F.m * (2:ℝ)^(A*q)
  extras : (F.e:ℝ) ≤ F.m * (2:ℝ)^(A*Φ n-q/(n:ℝ)^2)
  maps : ∀ a b : ℕ, q ≤ a*b → ∃ G : Batch F.list a b,
    (G.first.cost:ℝ) ≤ (a:ℝ)*b*F.m*(2:ℝ)^(A*Φ n) ∧
    (G.right.cost:ℝ)+G.decode.cost ≤ F.m*(2:ℝ)^(A*q)

structure Short (η L c W : ℝ) (F : Formula) : Prop where
  copies : 0 < F.I
  nonempty : 0 < F.k
  rows : √(F.I:ℝ)*F.x ≤ L
  cols : √(F.I:ℝ)*F.y ≤ L
  width : L^(1/2-η) ≤ F.k
  fits : F.k ≤ min F.x F.y
  products : (F.t:ℝ) ≤ F.m * L^η
  extras : (F.e:ℝ) ≤ F.m * L^(-c)
  valid : ∀ (K : Type u) [Field K], (F.reduce K).multiple (integers K).map 1
  maps : ∀ (K : Type u) [Field K], ∀ a b : ℕ, logb 2 L ≤ (a:ℝ)*b →
    ∃ G : Batch (F.reduce K) a b,
      (G.first.cost:ℝ) ≤ (a:ℝ)*b*F.m*W ∧
      (G.right.cost:ℝ)+G.decode.cost ≤ F.m*L^η

private theorem side {I C : ℕ} (hI : 0 < I) (hC : 0 < C) (hL : 0 < L)
    (h : logb 2 I / 2 + logb 2 C ≤ logb 2 L) :
    √(I:ℝ)*C ≤ L := by
  apply (Real.logb_le_logb (by norm_num : (1:ℝ) < 2) (by positivity) hL).mp
  rw [Real.logb_mul (by positivity) (by positivity)]
  have e : logb 2 √(I:ℝ) = logb 2 I / 2 := by
    rw [Real.logb,Real.log_sqrt (by positivity),Real.logb]
    ring
  rwa [e]

private theorem power {x y : ℝ} (hL : 0 < L) (le : x ≤ logb 2 L * y) :
    (2:ℝ)^x ≤ L^y := by
  have h := Real.rpow_le_rpow_of_exponent_le (by norm_num : (1:ℝ) ≤ 2) le
  rwa [Real.rpow_mul (by norm_num),Real.rpow_logb (by norm_num) (by norm_num) hL] at h

/-! The same integral networks run over every field. First check
evaluation on integer inputs. Transposition then extends the check on
the basis vectors to arbitrary field inputs. -/
namespace Change
open Transpose ScanCircuit
variable {I O J R : Type} {K : Type u} [Field K]

def gate (K : Type u) [Field K] : Gate ℤ R → Gate K R
  | .clear i => .clear i
  | .scale c i => .scale c i
  | .add i j => .add i j
  | .sub i j => .sub i j

def net (K : Type u) [Field K] (C : Network ℤ I O) : Network K I O where
  Reg := C.Reg
  eqReg := C.eqReg
  regs := C.regs
  distinct := C.distinct
  inputs := C.inputs
  outputs := C.outputs
  inDistinct := C.inDistinct
  outDistinct := C.outDistinct
  input := C.input
  output := C.output
  gates := C.gates.map (gate K)

theorem cost (K : Type u) [Field K] (C : Network ℤ I O) : (net K C).cost = C.cost := by
  have eq : (Gate.cost ∘ gate K : Gate ℤ C.Reg → ℕ) = Gate.cost := by
    funext g; cases g <;> rfl
  simp only [Network.cost,net,List.map_map,eq]

private theorem actions [DecidableEq R] (K : Type u) [Field K]
    (l : List (Gate ℤ R)) (x : R → ℤ) :
    (l.map (gate K)).foldl Gate.run (fun i => (x i : K)) =
      fun i => ((l.foldl Gate.run x i : ℤ) : K) := by
  induction l generalizing x with
  | nil => rfl
  | cons g l ih =>
    have eq : Gate.run (fun i => (x i : K)) (gate K g) = fun i => ((g.run x i : ℤ):K) := by
      funext i
      cases g <;> simp only [gate,Gate.run,put] <;> split <;> simp
    rw [List.map_cons,List.foldl_cons,List.foldl_cons,eq,ih]

private theorem init [DecidableEq R] (K : Type u) [Field K] (p : I → R) (x : I → ℤ)
    (l : List I) : scatter p (fun i => (x i : K)) l = fun i => ((scatter p x l i : ℤ) : K) := by
  have h (y : R → ℤ) :
      l.foldl (fun v i => put v (p i) (v (p i) + (x i:K))) (fun j => (y j:K)) =
        fun j => ((l.foldl (fun v i => put v (p i) (v (p i) + x i)) y j : ℤ) : K) := by
    induction l generalizing y with
    | nil => rfl
    | cons i l ih =>
      have e : put (fun j => (y j:K)) (p i) ((y (p i):K) + x i) =
          fun j => ((put y (p i) (y (p i) + x i) j : ℤ) : K) := by
        funext j; simp [put]
      rw [List.foldl_cons,List.foldl_cons,e,ih]
  simpa only [scatter,Int.cast_zero] using h (fun _ => 0)

theorem eval (K : Type u) [Field K] (C : Network ℤ I O) (x : I → ℤ) (o : O) :
    (net K C).eval (fun i => (x i : K)) o = (C.eval x o : K) := by
  let _ := C.eqReg
  have e := congrArg (fun y => (C.gates.map (gate K)).foldl Gate.run y)
    (init K C.input x C.inputs.entries)
  exact congrArg (fun y => y (C.output o))
    (e.trans (actions K C.gates (scatter C.input x C.inputs.entries)))

theorem row (C : Network ℤ I O) (o : O) (js : List J) (p : J → I) (f : J → ℤ)
    (h : ∀ x, C.eval x o = sumOn js (fun j => f j * x (p j))) (X : I → K) :
    (net K C).eval X o = sumOn js (fun j => (f j:K)*X (p j)) := by
  classical
  let D := net K C
  have e (i : I) : D.transpose.eval (basis o) i =
      sumOn js (fun j => (f j:K)*basis (K := K) (p j) i) := by
    have base : basis (K := K) i = fun u => ((basis (K := ℤ) i u) : K) := by
      funext u; simp [basis,put]
    rw [Network.transpose_entry,base,show D = net K C from rfl,eval,h]
    change (integers K).map (sumOn js _) = _
    rw [(integers K).sum]
    apply MultiTensor.congr_sum
    intro j _
    rw [Function.comp_apply,(integers K).mul]
    change (f j:K) * ((basis (K := ℤ) i (p j)):K) = _
    simp [basis,put,eq_comm]
  have step := D.eval_transpose X (basis o)
  rw [pairing_swap,pairing_basis _ D.outDistinct,pairing_swap] at step
  refine step.trans ?_
  change sumOn D.inputs.entries (fun i => D.transpose.eval (basis o) i * X i) = _
  simp only [e,MultiTensor.sum_mul,mul_assoc]
  rw [PacketRecovery.packet_swap]
  apply MultiTensor.congr_sum
  intro j _
  rw [← MultiTensor.mul_sum]
  exact congrArg ((f j:K)*·) (pairing_basis _ D.inDistinct (p j) X)


def batch (K : Type u) [Field K] {a b : ℕ} {F : Formula} (G : Batch F.list a b) :
    Batch (F.reduce K) a b where
  first := net K G.first
  right := net K G.right
  decode := net K G.decode
  first_ok := by
    intro X p z
    refine (row G.first (p,z) (blocks F.I F.x F.y).entries (fun j => (p,j))
      (F.list.row z) (fun x => G.first_ok x p z) X).trans ?_
    apply MultiTensor.congr_sum
    intro j _
    exact congrArg (· * X (p,j)) (F.list.rescale_row (integers K) 1 z j).symm
  right_ok := by
    intro X w
    exact row G.right w (blocks F.I F.y F.k).entries id (F.list.right w)
      (fun x => G.right_ok x w) X
  decode_ok := by
    intro X o
    simp only [Formula.reduce,ListForm.rescale,one_mul]
    exact row G.decode o (List.finRange F.t) id (fun w => F.list.output w o)
      (fun x => G.decode_ok x o) X

end Change

theorem extract {F : Formula} (hL : 0 < L) (r : Rates n q A η (logb 2 L))
    (b : Budget n q A F) :
    Short.{u} η L (saving n) (2^(A*Φ n)) F := by
  have p := power hL r.work
  have sides := le_min_iff.mp b.fits
  have rows := side b.copies (lt_of_lt_of_le b.nonempty sides.1) hL
    (by linarith only [b.multiplicity,b.rows,r.side])
  have cols := side b.copies (lt_of_lt_of_le b.nonempty sides.2) hL
    (by linarith only [b.multiplicity,b.cols,r.side])
  have w := (Real.le_logb_iff_rpow_le (by norm_num : (1:ℝ) < 2)
    (by exact_mod_cast b.nonempty : (0:ℝ) < F.k)).mp (r.width.trans b.width)
  rw [Real.rpow_mul (by norm_num),Real.rpow_logb (by norm_num) (by norm_num) hL] at w
  refine ⟨b.copies,b.nonempty,rows,cols,w,b.fits,
    b.products.trans (mul_le_mul_of_nonneg_left p (by positivity)),
    b.extras.trans (mul_le_mul_of_nonneg_left (power hL r.extra) (by positivity)),
    F.field b.valid,?_⟩
  intro K field a d room
  have fit : q ≤ a*d := by exact_mod_cast r.upper.trans room
  obtain ⟨G,first,vector⟩ := b.maps a d fit
  refine ⟨Change.batch K (F := F) G,?_,?_⟩
  · simpa only [Change.batch,Change.cost] using first
  · simpa only [Change.batch,Change.cost] using
      vector.trans (mul_le_mul_of_nonneg_left p (Nat.cast_nonneg F.m))

/-- Symmetric, untilted part of the integral short list. -/
def IntegralBudgets : Prop :=
  ∃ (A : ℝ) (start : ℕ), 0 ≤ A ∧
    ∀ n ≥ start, ∀ q ≥ Φ n, ∃ F, Budget n q A F

/-- A single formula works over every field, for every sufficiently
large real scale L. The constants are independent of L and the field. -/
theorem short_list (integral : IntegralBudgets) (hη : 0 < η) (half : η < 1/2) :
    ∃ (c W : ℝ), 0 < c ∧ 0 < W ∧
    ∀ᶠ L : ℝ in atTop, ∃ F : Formula, Short.{u} η L c W F := by
  obtain ⟨A,start,hA,make⟩ := integral
  obtain ⟨n,hn,big,small⟩ := choose_n (A := A) start hη
  have np : 0 < n := by omega
  refine ⟨saving n,2^(A*Φ n),by unfold saving; positivity,by positivity,?_⟩
  have h := (Real.tendsto_logb_atTop (by norm_num : (1:ℝ) < 2)).eventually
    (eventually_ge_atTop (threshold A η n))
  filter_upwards [h,eventually_gt_atTop (0:ℝ)] with L hL pos
  have bounds := rates big hA hη half small hL
  obtain ⟨F,ok⟩ := make n hn _ bounds.lower
  exact ⟨F,extract pos bounds ok⟩

end
end ThinMatmul.ShortListScale
