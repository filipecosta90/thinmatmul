import ThinMatmul.Crop

/-!
The reduction from narrow panels and one finite formula to Theorem 1.1.
All sizes are ordinary Fin matrices. β=z/(2(z+2)) approaches 1/2 and
the integer r satisfies N ≤ r^e for a fixed positive e. Thus the relative
product excess is at most a constant times N^(-1/e).
-/
namespace ThinMatmul.FixedWidth
open Lean.Grind ThinMatmul.Scaling ThinMatmul.Crop ThinMatmul.PowerFormula
open ThinMatmul.WeightedRows ThinMatmul.ScanCost
universe u
variable {K : Type u} {R T : Type} {N m b k L B t z c : Nat}

abbrev Formula (K : Type u) (b k : Nat) (R T : Type) :=
  Seed K (Fin b × Fin b) (Fin b × Fin k) R T (Fin b × Fin k)

variable (S : Formula K b k R T) [CommRing K]

/-- Precisely the interface needed from the earlier finite formula lemma. The width
requirement here has extra slack relative to η = 1/(4·step). -/
structure FormulaOK (B t z L : Nat) : Prop where
  arithmetic : Scaling.Finite S b t z L
  bounded : b ≤ B
  wide : b^(z+1) ≤ k^(2*(z+2))
  cover : ∀ o, o ∈ S.outputs
  valid : S.Valid (matrixTarget b k)
  tracked : S.Tracked
  plain : S.Plain

/-- Panel interface used in Section 3. Smaller widths are allowed. -/
def Panels (mode : Mode) (K : Type u) [CommRing K] (t c : Nat) :=
  ∀ n v : Nat, 0 < v → v^t ≤ n →
    ∃ P : Kernel K n v mode, P.Correct ∧ P.work ≤ c*(n*n) ∧
      P.products*v ≤ n*n*(v+c)

structure Plan (mode : Mode) (K : Type u) [CommRing K] (b k h N m : Nat) where
  n : Nat
  d : Nat
  v : Nat
  kernel : Kernel K n v mode
  hv : 0 < v
  code : MarkedRows.Code K 1 h d
  rows : N ≤ (blocks n b d).length
  cols : m ≤ (digits k d).length

variable {mode : Mode} [DecidableEq R] [DecidableEq T]

def Plan.run {h : Nat} (p : Plan mode K b k h N m) :=
  ordinary (S.program p.kernel p.code p.hv) p.rows p.cols

def Plan.work {h : Nat} (p : Plan mode K b k h N m) := S.operations p.kernel p.code

def Plan.products {h : Nat} (p : Plan mode K b k h N m) := S.products p.kernel 1 h p.d

def workConstant (S : Formula K b k R T) (t z L c : Nat) :=
  4 * S.overhead 1 (denominator t z) L c

theorem large (ok : FormulaOK S B t z L) (panels : Panels mode K t c)
    (enough : threshold B t z ≤ N) (want : m^(2*(z+2)) ≤ N^z) :
    ∃ (p : Plan mode K b k (denominator t z) N m) (r : Nat),
      0 < r ∧ N ≤ r^saving B t z ∧
      p.work S ≤ workConstant S t z L c * (N*N) ∧
      p.products S * r ≤ N*N*(r + (4*(3*c+2)+3)) ∧
      ∀ X Y, p.run S X Y = multiply X Y := by
  have f := ok.arithmetic
  obtain ⟨i,hi,low,top⟩ := scale_choice f.side ok.bounded f.theta enough
  let d := depth t z i
  let n := cutoff N (b^d)
  let v := b^i*b^i
  let r := 2^i
  have hr : 0 < r := Nat.pow_pos (by decide)
  have hp : 0 < b^d := Nat.pow_pos (Nat.lt_of_lt_of_le (by decide) f.side)
  obtain ⟨hh,_,room,fit,_⟩ := parameters f.side f.theta low (rfl : n = cutoff N (b^d))
  have nr : N ≤ (blocks n b d).length := by
    rw [blocks_length]; exact (pad hp room rfl).1
  have mk : m ≤ (digits k d).length := by
    rw [digits_length]; exact width f.side hi top ok.wide want
  have budget := Scaling.budget S f hi low (rfl : n = cutoff N (b^d))
  have hv : 0 < v := Nat.lt_of_lt_of_le (Nat.mul_pos hr hr) budget.panel
  obtain ⟨P,hP,cost,price⟩ := panels n v hv fit
  have small : r ≤ v := Nat.le_trans (Nat.le_mul_of_pos_left _ hr) budget.panel
  have bill : P.products*r ≤ n*n*(r+c) := by
    apply Nat.le_of_mul_le_mul_right _ hv
    have h1 := Nat.mul_le_mul_right r price
    have h2 := Nat.mul_le_mul_left (n*n*c) small
    grind
  obtain ⟨code,_,work,rank,correct⟩ :=
    S.reduction P _ ok.valid ok.tracked ok.plain hP budget cost bill
  let p : Plan mode K b k (denominator t z) N m := ⟨n,d,v,P,hv,code,nr,mk⟩
  have dim : S.N.inputs.size^d = b^d*b^d := by rw [f.size, Nat.mul_pow]
  rw [dim] at work rank
  refine ⟨p,r,hr,saving_power ok.bounded (by unfold start at hi; omega) top,
    pad_work hp room rfl hr work, pad_rank hp room rfl hr rank, ?_⟩
  intro X Y
  exact ordinary_correct _ nr mk
    (fun x y i o ho => correct x y i o ((mem_words _ _ _).mpr ⟨ho,fun j _ => ok.cover j⟩)) X Y

end ThinMatmul.FixedWidth
