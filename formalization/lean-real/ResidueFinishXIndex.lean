import ResidueFinishXDigits

/-! Numeric source indexing by left-to-right table probes. Scans compare
explicit lists of the spare digit and the ordinary digit at each axis.
An arbitrary equality oracle occurs only in the specification. -/
set_option autoImplicit false
set_option maxHeartbeats 920000
set_option maxRecDepth 6500
namespace ThinMatmul.IntegralAlgebra.Modular.Expr.Select.Numeric
open SpareCopies
variable {M : ℕ} (hm : 0 < M)

def code (h : ℕ) : (xs : List (Part M)) → Cell hm h xs → List ℕ
  | [],_ => []
  | _::xs,z => z.1.1.val :: z.1.2.val :: code h xs z.2

theorem code_length (h : ℕ) (xs : List (Part M)) (z : Cell hm h xs) :
    (code hm h xs z).length = 2*xs.length := by
  induction xs with
  | nil => rfl
  | cons p xs ih => erw [code,List.length_cons,List.length_cons,ih,List.length_cons,Nat.mul_succ]

theorem code_small (h : ℕ) (xs : List (Part M)) (z : Cell hm h xs) :
    ∀ i ∈ code hm h xs z, i ≤ M+h := by
  induction xs with
  | nil => simp [code]
  | cons p xs ih =>
    have a : z.1.1.val < h+1 := z.1.1.isLt
    have b : z.1.2.val < M := z.1.2.isLt.trans_le (Nat.le_of_dvd hm (divides hm p))
    rw [code,List.forall_mem_cons,List.forall_mem_cons]
    exact ⟨by omega,by omega,ih _⟩

theorem code_injective (h : ℕ) (xs : List (Part M)) : Function.Injective (code hm h xs) := by
  induction xs with
  | nil => exact fun _ _ _ => Subsingleton.elim (α:=Unit) _ _
  | cons p xs ih =>
    intro x y e
    simp only [code,List.cons.injEq] at e
    exact Prod.ext (Prod.ext (Fin.ext e.1) (Fin.ext e.2.1)) (ih e.2.2)

def equal : List ℕ → List ℕ → Bool × ℕ
  | [], [] => (true,1)
  | _::_, [] | [], _::_ => (false,1)
  | a::x,b::y =>
    let r := equal x y
    (decide (a=b) && r.1,r.2+4)

theorem equal_yes (x y : List ℕ) : (equal x y).1 = true ↔ x = y := by
  induction x generalizing y with
  | nil => cases y <;> simp [equal]
  | cons a x ih => cases y <;> simp [equal,ih]

theorem equal_fee (x y : List ℕ) : (equal x y).2 ≤ 1+4*x.length := by
  induction x generalizing y with
  | nil => cases y <;> simp [equal]
  | cons a x ih =>
    cases y with
    | nil => simp [equal]
    | cons b y =>
      simp only [equal,List.length_cons,Nat.mul_succ,← add_assoc]
      exact Nat.add_le_add_right (ih _) _

def seek (x : List ℕ) : List (List ℕ) → ℕ × ℕ
  | [] => (0,1)
  | y::ys =>
    let c := equal x y
    if c.1 then (0,c.2+3) else
      let b := seek x ys
      (b.1+1,c.2+3+b.2)

theorem seek_fee (x : List ℕ) (ys : List (List ℕ)) :
    (seek x ys).2 ≤ 1+ys.length*(4+4*x.length) := by
  induction ys with
  | nil => simp [seek]
  | cons y ys ih =>
    have e := equal_fee x y
    rw [seek,List.length_cons,Nat.succ_mul]
    dsimp only
    split <;> dsimp only <;> omega

theorem seek_first {S : Type} [DecidableEq S] {f : S → List ℕ}
    (hf : Function.Injective f) (x : S) (ys : List S) :
    (seek (f x) (ys.map f)).1 = ys.idxOf x := by
  induction ys with
  | nil => simp [seek]
  | cons y ys ih =>
    rw [List.map_cons,seek,List.idxOf_cons]
    simp only [equal_yes,hf.eq_iff,beq_iff_eq]
    by_cases e : x = y
    · subst y; simp
    · simp [e,Ne.symm e,ih]
end ThinMatmul.IntegralAlgebra.Modular.Expr.Select.Numeric
