import TowerMeter

/-! Evaluate a tensor or root query and meter the operations. For a
basis product the indices descend by division and remainder. For a root
power only the first occurrence of the indicated variable contributes. -/
set_option autoImplicit false
set_option maxHeartbeats 800000
namespace ThinMatmul.IntegralAlgebra.Digits
open Fourier (Order rank common)
variable {M Z : ℕ}

inductive Query where
  | basis (j k : ℕ)
  | single (p : Order) (e : ℕ)

def Fits (M Z : ℕ) : Query → Prop
  | .basis j k => j ≤ M ∧ k ≤ M
  | .single p e => p.size ≤ M ∧ e ≤ Z

structure Visit where
  exponent : ℕ
  tail : Query
  meter : Meter

def visit (q : Order) (r : ℕ) : Query → Visit
  | .basis j k =>
    let e := j/r + k/r
    ⟨e,.basis (j%r) (k%r),⟨6,max (max j k) e⟩⟩
  | .single p e =>
    let m : Meter := ⟨6,max (max p.p p.a) e⟩
    if p = q then ⟨e,.single p 0,m⟩ else ⟨0,.single p e,m⟩

theorem visit_spec (q : Order) (r : ℕ) (a : Query) (f : Fits M Z a) :
    Fits M Z (visit q r a).tail ∧ (visit q r a).exponent ≤ 2*M+Z ∧
    (visit q r a).meter.steps = 6 ∧ (visit q r a).meter.peak ≤ 2*M+Z := by
  cases a with
  | basis j k =>
    obtain ⟨le,lk⟩ := f
    have := Nat.div_le_self j r
    have := Nat.div_le_self k r
    simp only [visit,Fits,max_le_iff]
    exact ⟨⟨(Nat.mod_le ..).trans le,(Nat.mod_le ..).trans lk⟩,by omega,trivial,by omega⟩
  | single p e =>
    obtain ⟨le,he⟩ := f
    have := exponents p
    by_cases eq : p = q <;>
      simp only [visit,eq,↓reduceIte,Fits,max_le_iff] <;> subst_vars <;> (repeat' constructor) <;> omega

def digit (h : Head) (i e : ℕ) : ℤ :=
  let v := e % h.size
  if v < h.degree then
    if v = i then 1 else 0
  else
    if i % h.stride = v - h.degree then -1 else 0

theorem digit_eq (q : Order) (i e : ℕ) : digit (prepare q) i e = signed q i e := by
  obtain ⟨a,b,c,_⟩ := prepared q
  simp only [digit,a,b,c,signed]

theorem digit_small (h : Head) (i e : ℕ) : (digit h i e).natAbs ≤ 1 := by
  simp only [digit]
  split <;> split <;> decide

/-- The last twelve operations allow for two index operations, up to
five reduction operations, one sign multiplication and list control.
Peak includes all operands for these operations. Intermediate remainders,
quotients and truncated subtractions can only decrease the dividend. -/
def lookup : List Order → ℕ → Query → ℤ × Meter
  | [], _, _ => (1,⟨1,1⟩)
  | q::l, i, a =>
    let h := prepare q
    let r := suffix l
    let v := visit q r.1 a
    let z := digit h (i / r.1) v.exponent
    let w := lookup l (i % r.1) v.tail
    (z*w.1,h.meter ⋄ r.2 ⋄ v.meter ⋄ w.2 ⋄ ⟨12,max i v.exponent⟩)

theorem lookup_tensor (l : List Order) (i j k : Fin (rank l)) :
    (lookup l i.val (.basis j.val k.val)).1 = tensor l i j k := by
  induction l with
  | nil => rfl
  | cons q l ih =>
    have s := (suffix_spec l le_rfl).1
    rw [tensor,← ih]
    simp only [lookup,visit,s,digit_eq,Copies.major,Copies.minor]

theorem lookup_variable (p : Order) (l : List Order) (e : ℕ) (i : Fin (rank l)) :
    (lookup l i.val (.single p e)).1 = variablePower p l e i := by
  induction l generalizing e with
  | nil => rfl
  | cons q l ih =>
    have s := (suffix_spec l le_rfl).1
    rw [variablePower,← ih]
    by_cases h : p = q <;>
      simp only [lookup,visit,s,digit_eq,Copies.major,Copies.minor,h,↓reduceIte]

def level (M : ℕ) := M+6 + (1+M*(M+8)) + 6 + 12

theorem lookup_spec (l : List Order) (small : common l ≤ M) (i : ℕ) (hi : i ≤ M)
    (a : Query) (f : Fits M Z a) :
    (lookup l i a).1.natAbs ≤ 1 ∧
    (lookup l i a).2.steps ≤ 1 + l.length * level M ∧
    (lookup l i a).2.peak ≤ 2*M+Z := by
  have pos := (common_pos l).trans_le small
  induction l generalizing i a with
  | nil => simp [lookup]; omega
  | cons q l ih =>
    let r := suffix l
    let v := visit q r.1 a
    obtain ⟨hf,he,hs,hv⟩ := visit_spec q r.1 a f
    obtain ⟨c,d,w⟩ := ih (tail_bound small)
      (i % r.1) ((Nat.mod_le ..).trans hi) v.tail hf
    have cap := order_bound small q List.mem_cons_self
    have hp := (prepared q).2.2.2.2.trans cap
    have ha := (exponents q).2.trans cap
    have hz := (suffix_spec l (tail_bound small)).2.2
    have le := (length_bound l).trans (tail_bound small)
    have hy : r.2.steps ≤ 1 + M*(M+8) :=
      (suffix_spec l (tail_bound small)).2.1.trans
        (Nat.add_le_add_left (Nat.mul_le_mul_right _ (by omega)) 1)
    simp only [lookup,Meter.thenDo,Int.natAbs_mul,List.length_cons,Nat.succ_mul,max_le_iff]
    refine ⟨Nat.mul_le_mul (digit_small ..) c,?_,?_⟩
    · rw [(prepared q).2.2.2.1,level]
      unfold v r at *
      unfold level at d
      omega
    · unfold v r at *
      omega

end ThinMatmul.IntegralAlgebra.Digits
