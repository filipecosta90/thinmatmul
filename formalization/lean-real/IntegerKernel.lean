import WindowRows
import ResidueSyntax

/-! Integer representative of a routed sparse column. No inverse or
root-power instruction is required for a two-direction kernel. -/
set_option autoImplicit false
set_option maxHeartbeats 900000
namespace ThinMatmul.IntegralAlgebra.Modular
open PolynomialSplit BinarySplit
variable {m n a b i j u v : ℕ} {hm : 0 < m}

structure Raw (a : ℕ) (x : K hm) where
  val : ℤ
  height : val.natAbs ≤ a
  hit : (extension hm).h.map ((tower m).D.embed val) = x

namespace Raw
variable {x y : K hm}

def zero (a : ℕ) : Raw a (0 : K hm) :=
  ⟨0,Nat.zero_le _,by rw [(tower m).D.embed_zero,(extension hm).h.zero]⟩

def one : Raw 1 (1 : K hm) :=
  ⟨1,le_rfl,by rw [(tower m).D.embed_one,(extension hm).h.one]⟩

def weaken (h : Raw u x) (le : u ≤ v) : Raw v x :=
  ⟨h.val,h.height.trans le,h.hit⟩

def add (h : Raw u x) (k : Raw v y) : Raw (u+v) (x+y) :=
  ⟨h.val+k.val, (Int.natAbs_add_le ..).trans (Nat.add_le_add h.height k.height), by
    rw [(tower m).D.embed_add,(extension hm).h.add,h.hit,k.hit]⟩

def neg (h : Raw u x) : Raw u (-x) := by
  refine ⟨-h.val,by rw [Int.natAbs_neg]; exact h.height,?_⟩
  have e := (tower m).D.embed_add (-h.val) h.val
  rw [neg_add_cancel,(tower m).D.embed_zero] at e
  have z := congrArg (extension hm).h.map e
  rw [(extension hm).h.zero,(extension hm).h.add,h.hit] at z
  grind

def sub (h : Raw u x) (k : Raw v y) : Raw (u+v) (x-y) := by
  rw [Lean.Grind.Ring.sub_eq_add_neg]
  exact h.add k.neg

def instr (h : Raw u x) : Expr m := .int h.val

theorem eval (h : Raw u x) : h.instr.eval hm = x := h.hit

theorem size (h : Raw u x) {C : ℕ} (hi : u ≤ 2^C) : h.instr.size ≤ C + 1 := by
  change 1 + h.val.natAbs.log2 ≤ _
  rw [Nat.add_comm]
  apply Nat.succ_le_succ
  by_cases e : h.val.natAbs = 0
  · rw [e]; exact Nat.zero_le _
  exact Nat.le_of_lt_succ ((Nat.log2_lt e).mpr
    ((h.height.trans hi).trans_lt (Nat.pow_lt_pow_right (by decide) (Nat.lt_succ_self _))))

theorem integral (h : Raw u x) : Recover.integral hm x = (tower m).D.embed h.val :=
  (congrArg (Recover.integral hm) h.hit.symm).trans (Recover.integral_embed _ _)
def shifted {f : Poly (K hm)} (h : ∀ i, Raw u (f i)) (r i : ℕ) :
    Raw u (shift r f i) := by
  unfold shift
  split
  · exact h _
  · exact zero _

def merged (q : Poly (K hm)) (h : ∀ i, Raw 1 (q i)) (r n : ℕ)
    (j : Fin (n+1)) (i : ℕ) : Raw 1 (merge r n q 0 j i) := by
  induction n generalizing q with
  | zero =>
    have e : j = 0 := by omega
    rw [e]
    exact h i
  | succ n ih =>
    cases j using Fin.cases with
    | zero =>
      simp only [merge,cons_zero,zero_at,shift_zero]
      change Raw 1 (low r q i - 0)
      rw [Lean.Grind.Ring.sub_eq_add_neg,Lean.Grind.AddCommGroup.neg_zero,
          Lean.Grind.Semiring.add_zero]
      unfold low
      split
      · exact h _
      · exact zero _
    | succ j =>
      rw [merge,cons_succ,add_at,add_at]
      have e : first n (0 : Poly (K hm)) j i = 0 := by cases j using Fin.cases <;> rfl
      change Raw 1 (first n (0 : Poly (K hm)) j i + merge r n (drop r q) 0 j i)
      rw [e,Lean.Grind.Semiring.add_comm,Lean.Grind.Semiring.add_zero]
      exact ih (drop r q) (fun _ => h _) j

def combined {g : Rows (K hm) (n+1)}
    (h : ∀ j i, Raw 1 (g j i)) (r i : ℕ) :
    Raw (n+1) (combine r n g i) := by
  induction n generalizing i with
  | zero => exact h _ _
  | succ n ih =>
    refine ((h 0 i).add (shifted (fun k => ih (g:=tail g) (fun j => h j.succ) k) r i)).weaken ?_
    omega

def back {g : Rows (K hm) n} {z : Poly (K hm)}
    (h : ∀ j i, Raw 1 (g j i)) (q : ∀ i, Raw u (z i))
    (r : ℕ) (j : Fin (n+1)) (i : ℕ) : Raw (n+u) (backwards r n g z j i) := by
  induction n generalizing i with
  | zero =>
    rw [show j = 0 from by omega,Nat.zero_add]
    exact q i
  | succ n ih =>
    have child := ih (g:=tail g) (fun j => h j.succ)
    cases j using Fin.cases with
    | zero =>
      refine ((h 0 i).add (shifted (child 0) r i)).weaken ?_
      omega
    | succ j => exact (child j i).weaken (by omega)

end Raw
end ThinMatmul.IntegralAlgebra.Modular
