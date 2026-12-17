import IntegerKernelActual
/-!
Costed evaluation of signed dense entries. A visit is one signed gate
or a coordinate operation (read, branch, reindex, slot adjustment).
The counters include the left-to-right scans for transport and the
zero branches. All intermediate signed magnitudes are bounded by
the number of visits to the corresponding subtree.
-/
set_option autoImplicit false
set_option maxHeartbeats 900000
namespace ThinMatmul.IntegralAlgebra.Modular.Charge
open PolynomialSplit BinarySplit
variable {m n a b i j u v : ℕ} {hm : 0 < m}


/-- Bit length including the sign and a fixed-width encoding for zero. -/
def signed (x : ℤ) := x.natAbs.log2+2

/-- Exact signed arithmetic traffic. Each addition reads both operands and
writes its output, a negation reads and writes, and a discarded value
retains the traffic of its entire computation. Extra coordinate visits
are charged separately. -/
inductive Ledger : ℕ → ℤ → ℕ → Prop
  | zero : Ledger 1 0 (signed 0)
  | one : Ledger 1 1 (signed 1)
  | tick {n x c} : Ledger n x c → (k : ℕ) → Ledger (n+k) x c
  | erase {n x c} : Ledger n x c → Ledger (n+1) 0 (c+signed 0)
  | neg {n x c} : Ledger n x c → Ledger (n+1) (-x) (c+signed x+signed (-x))
  | add {n x c r y d} : Ledger n x c → Ledger r y d →
      Ledger (n+r+1) (x+y) (c+d+signed x+signed y+signed (x+y))

theorem Ledger.high {n c : ℕ} {x : ℤ} (e : Ledger n x c) : x.natAbs ≤ n := by
  induction e with
  | zero | one => decide
  | tick _ _ ih => omega
  | erase => exact Nat.zero_le _
  | neg _ ih => rw [Int.natAbs_neg];omega
  | add _ _ ih ih' => exact (Int.natAbs_add_le ..).trans (Nat.le_succ_of_le (Nat.add_le_add ih ih'))

theorem Ledger.bits {n c : ℕ} {x : ℤ} (e : Ledger n x c) (l : n ≤ a) :
    c ≤ n*(3*(a+2)) := by
  have width (v : ℤ) (h : v.natAbs ≤ a) : signed v ≤ a+2 :=
    Nat.add_le_add_right ((Nat.log2_le_self _).trans h) _
  induction e with
  | zero => have := width 0 (by simp);rw [Nat.one_mul];omega
  | one => have := width 1 (by simpa using l);rw [Nat.one_mul];omega
  | tick _ _ ih => exact (ih (by omega)).trans (Nat.mul_le_mul_right _ (by omega))
  | erase _ ih =>
    have := ih (by omega)
    have := width 0 (by simp)
    rw [Nat.succ_mul];omega
  | @neg n x c u ih =>
    have hx := u.high.trans (show n ≤ a by omega)
    have := width x hx
    have := width (-x) (by rw [Int.natAbs_neg];exact hx)
    have := ih (by omega)
    rw [Nat.succ_mul];omega
  | @add n x c r y d u v ih ih' =>
    have := width x (u.high.trans (by omega))
    have := width y (v.high.trans (by omega))
    have := width (x+y) ((Ledger.add u v).high.trans l)
    have := ih (by omega)
    have := ih' (by omega)
    rw [Nat.succ_mul,Nat.add_mul];omega

structure Ticket (a : ℕ) (x : K hm) where
  ops : ℕ
  paid : ops ≤ a
  raw : Raw ops x
  trace : ∃ c, Ledger ops raw.val c

namespace Ticket
variable {x y : K hm}

def one : Ticket 1 (1 : K hm) := ⟨1,le_rfl,Raw.one,⟨_,.one⟩⟩
def zero : Ticket 1 (0 : K hm) := ⟨1,le_rfl,Raw.zero 1,⟨_,.zero⟩⟩

def weaken (h : Ticket u x) (le : u ≤ v) : Ticket v x :=
  ⟨h.ops,h.paid.trans le,h.raw,h.trace⟩

def tick (h : Ticket u x) (k : ℕ) : Ticket (u+k) x :=
  ⟨h.ops+k,Nat.add_le_add_right h.paid _,h.raw.weaken (Nat.le_add_right ..),
    by obtain ⟨_,u⟩ := h.trace;exact ⟨_,u.tick k⟩⟩

def add (h : Ticket u x) (k : Ticket v y) : Ticket (u+v+1) (x+y) :=
  ⟨h.ops+k.ops+1,Nat.succ_le_succ (Nat.add_le_add h.paid k.paid),
    (h.raw.add k.raw).weaken (Nat.le_succ _),by
      obtain ⟨_,u⟩ := h.trace;obtain ⟨_,v⟩ := k.trace;exact ⟨_,u.add v⟩⟩

def neg (h : Ticket u x) : Ticket (u+1) (-x) :=
  ⟨h.ops+1,Nat.succ_le_succ h.paid,h.raw.neg.weaken (Nat.le_succ _),
    by obtain ⟨_,u⟩ := h.trace;exact ⟨_,u.neg⟩⟩

def sub (h : Ticket u x) (k : Ticket v y) : Ticket (u+v+2) (x-y) := by
  rw [Lean.Grind.Ring.sub_eq_add_neg]
  exact h.add k.neg

theorem exact (h : Ticket u x) (k : Raw a x) : h.raw.val = k.val := by
  have e := (extension hm).inj (h.raw.hit.trans k.hit.symm)
  have eq := congrArg ((tower m).D.coord (tower m).D.index) e
  rw [(tower m).D.retract,(tower m).D.retract] at eq
  exact eq

theorem exact_instr (h : Ticket u x) (k : Raw a x) : h.raw.instr = k.instr :=
  congrArg Expr.int (h.exact k)

def shifted {f : Poly (K hm)} (h : ∀ i, Ticket u (f i)) (r i : ℕ) :
    Ticket (u+1) (shift r f i) := by
  unfold shift
  split
  · exact (h _).tick 1
  · exact zero.weaken (by omega)

def merged (q : Poly (K hm)) (h : ∀ i, Ticket 4 (q i)) (r n : ℕ)
    (j : Fin (n+1)) (i : ℕ) : Ticket (4*n+8) (merge r n q 0 j i) := by
  induction n generalizing q with
  | zero =>
    have e : j = 0 := by omega
    rw [e]
    exact (h i).tick 4
  | succ n ih =>
    cases j using Fin.cases with
    | zero =>
      simp only [merge,cons_zero,zero_at,shift_zero]
      change Ticket _ (low r q i - 0)
      rw [Lean.Grind.Ring.sub_eq_add_neg,Lean.Grind.AddCommGroup.neg_zero,
          Lean.Grind.Semiring.add_zero]
      unfold low
      split
      · exact ((h _).tick 4).weaken (by omega)
      · exact (zero.tick 3).weaken (by omega)
    | succ j =>
      rw [merge,cons_succ,add_at,add_at]
      have e : first n (0 : Poly (K hm)) j i = 0 := by cases j using Fin.cases <;> rfl
      change Ticket _ (first n (0 : Poly (K hm)) j i + merge r n (drop r q) 0 j i)
      rw [e,Lean.Grind.Semiring.add_comm (0 : K hm),Lean.Grind.Semiring.add_zero]
      exact ((ih (drop r q) (fun _ => h _) j).tick 4).weaken (by omega)

def combined {g : Rows (K hm) (n+1)}
    (h : ∀ j i, Ticket 2 (g j i)) (r i : ℕ) :
    Ticket (6*(n+1)) (combine r n g i) := by
  induction n generalizing i with
  | zero => exact (h _ _).tick 4
  | succ n ih =>
    refine (((h 0 i).add (shifted (fun k => ih (g:=tail g) (fun j => h j.succ) k) r i)).tick 2).weaken ?_
    omega

def back {g : Rows (K hm) n} {z : Poly (K hm)}
    (h : ∀ j i, Ticket 2 (g j i)) (q : ∀ i, Ticket u (z i))
    (r : ℕ) (j : Fin (n+1)) (i : ℕ) : Ticket (6*n+u+2) (backwards r n g z j i) := by
  induction n generalizing i with
  | zero =>
    rw [show j = 0 from by omega,Nat.mul_zero,Nat.zero_add]
    exact (q i).tick 2
  | succ n ih =>
    have child := ih (g:=tail g) (fun j => h j.succ)
    cases j using Fin.cases with
    | zero =>
      refine (((h 0 i).add (shifted (child 0) r i)).tick 2).weaken ?_
      omega
    | succ j => exact ((child j i).tick 2).weaken (by omega)

end Ticket
end ThinMatmul.IntegralAlgebra.Modular.Charge
