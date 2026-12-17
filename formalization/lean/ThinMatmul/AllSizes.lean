import ThinMatmul.FixedWidth
import ThinMatmul.PanelRank

/-!
A single theorem handles all positive sizes, including those below the
fixed scale cutoff. The constants use only bounds on the finite formula
and panel costs. The rank specialization constructs its own panels.
-/
namespace ThinMatmul.FixedWidth
open Lean.Grind ThinMatmul.PowerFormula ThinMatmul.Scaling ThinMatmul.Crop
universe u
variable {K : Type u} [CommRing K] {R T : Type} [DecidableEq R] [DecidableEq T]
  {N m b k L B t z c h : Nat} {mode : Mode}

inductive Implementation (mode : Mode) (K : Type u) [CommRing K] (b k h N m : Nat) where
  | direct
  | blocked (p : Plan mode K b k h N m)

variable (S : Formula K b k R T) (A : Implementation mode K b k h N m)

def Implementation.run (X : Fin N → Fin N → K) (Y : Fin N → Fin m → K) :=
  match A with
  | .direct => multiply X Y
  | .blocked p => p.run S X Y

def Implementation.work := match A with
  | .direct => 2*m*(N*N)
  | .blocked p => p.work S

def Implementation.products := match A with
  | .direct => m*(N*N)
  | .blocked p => p.products S

def workCap (B t z L c : Nat) :=
  4*(1600*(4609*denominator t z/1)*L + 3*c + 4*((B*B)^denominator t z*B) + 2)
    + 2*threshold B t z

def rankCap (B t z c : Nat) := (4*(3*c+2)+3) + (threshold B t z)^2

omit [DecidableEq R] [DecidableEq T] in
theorem overhead_le (ok : FormulaOK S B t z L) :
    workConstant S t z L c ≤ workCap B t z L c := by
  have f := ok.arithmetic
  have dh : 1 ≤ denominator t z := Nat.mul_pos (by decide) (step_pos f.theta)
  have hs : S.wires.length ≤ (B*B)^denominator t z * B := by
    by_cases e : S.wires.length = 0
    · rw [e]; exact Nat.zero_le _
    calc
      _ = S.wires.length^1 := by rw [Nat.pow_one]
      _ ≤ S.wires.length^denominator t z := Nat.pow_le_pow_right (by omega) dh
      _ ≤ _ := Nat.le_trans f.terms
        (Nat.mul_le_mul (Nat.pow_le_pow_left (Nat.mul_le_mul ok.bounded ok.bounded) _) ok.bounded)
  unfold workConstant workCap Seed.overhead
  omega

omit [CommRing K] [DecidableEq R] [DecidableEq T] in
theorem small_width (pos : 0 < N) (want : m^(2*(z+2)) ≤ N^z) : m ≤ N := by
  apply (Nat.pow_le_pow_iff_left (by omega : 2*(z+2) ≠ 0)).mp
  exact Nat.le_trans want (Nat.pow_le_pow_right pos (by omega))

omit [DecidableEq R] [DecidableEq T] in
theorem positive (ok : FormulaOK S B t z L) : 0 < saving B t z :=
  Nat.mul_pos (Nat.mul_pos (by decide) (Nat.lt_of_lt_of_le
    (Nat.lt_of_lt_of_le (by decide) ok.arithmetic.side) ok.bounded)) (step_pos ok.arithmetic.theta)

theorem all_sizes (ok : FormulaOK S B t z L) (panels : Panels mode K t c)
    (pos : 0 < N) (want : m^(2*(z+2)) ≤ N^z) :
    ∃ (A : Implementation mode K b k (denominator t z) N m) (r : Nat),
      0 < r ∧ N ≤ r^saving B t z ∧
      A.work S ≤ workCap B t z L c * (N*N) ∧
      A.products S * r ≤ N*N*(r + rankCap B t z c) ∧
      ∀ X Y, A.run S X Y = multiply X Y := by
  by_cases enough : threshold B t z ≤ N
  · obtain ⟨p,r,hr,hs,hw,hp,hc⟩ := large S ok panels enough want
    exact ⟨.blocked p,r,hr,hs,
      Nat.le_trans hw (Nat.mul_le_mul_right _ (overhead_le S ok)),
      Nat.le_trans hp (Nat.mul_le_mul_left _ (Nat.add_le_add_left (Nat.le_add_right _ _) _)),hc⟩
  have e : 1 ≤ saving B t z := positive S ok
  have size : N ≤ threshold B t z := by omega
  have sm := Nat.le_trans (small_width pos want) size
  refine ⟨.direct,N,pos,?_,?_,?_,fun _ _ => rfl⟩
  · simpa using Nat.pow_le_pow_right pos e
  · exact Nat.mul_le_mul_right _ (Nat.le_trans (Nat.mul_le_mul_left 2 sm)
      (Nat.le_add_left _ _))
  · change m*(N*N)*N ≤ N*N*_
    rw [Nat.mul_comm m, Nat.mul_assoc]
    apply Nat.mul_le_mul_left
    have h := Nat.mul_le_mul sm size
    unfold rankCap
    rw [Nat.pow_two]
    omega

omit [DecidableEq R] [DecidableEq T] in
theorem rank_panels : Panels .rank K 262144 16 := by
  intro n v pos size
  obtain ⟨P,h⟩ := Panel.plan_exists (n := v) (a := n) (b := n) size size pos
  refine ⟨.panel P,P.correct K,?_,Nat.le_trans h (Nat.mul_le_mul_left _ (by omega))⟩
  change P.products ≤ 16*(n*n)
  apply Nat.le_of_mul_le_mul_right _ pos
  apply Nat.le_trans h
  rw [Nat.mul_comm 16, Nat.mul_assoc (n*n) 16 v]
  exact Nat.mul_le_mul_left _ (by omega)

/-- The product bound now depends only on the finite formula. In this
specialization no work estimate for the panel additions is claimed. -/
theorem rank (ok : FormulaOK S B 262144 z L) (pos : 0 < N)
    (want : m^(2*(z+2)) ≤ N^z) :
    ∃ (A : Implementation .rank K b k (denominator 262144 z) N m) (r : Nat),
      0 < r ∧ N ≤ r^saving B 262144 z ∧
      A.products S * r ≤ N*N*(r + rankCap B 262144 z 16) ∧
      ∀ X Y, A.run S X Y = multiply X Y := by
  obtain ⟨A,r,hr,hs,_,hp,hc⟩ := all_sizes S ok rank_panels pos want
  exact ⟨A,r,hr,hs,hp,hc⟩

end ThinMatmul.FixedWidth
