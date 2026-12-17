import CurvePrefix

/-! Ternary codes for dyadic direction choices. The code records one
trit per scheduled pair and omits all off-schedule values. -/
set_option autoImplicit false
set_option maxHeartbeats 1100000
namespace ThinMatmul.Aspect.Splits.Mesh
open MultiState (Leg)
open ThinMatmul.Dyadic (Pair)
variable {n d : ℕ} {w : Choice} {z : Leg → ℝ} {q : Pair}

abbrev Code (n : ℕ) := Fin (3^(pairs n).length)

def catalog (n : ℕ) : List (Code n) := List.finRange _

def digit : Leg → ℕ
  | .x => 0
  | .y => 1
  | .z => 2

def write (w : Choice) : List Pair → ℕ
  | [] => 0
  | q::l => digit (w q) + 3 * write w l

theorem write_bound (w : Choice) (l : List Pair) : write w l < 3^l.length := by
  induction l with
  | nil => simp [write]
  | cons q l ih =>
    rw [write,List.length_cons,pow_succ']
    have h : digit (w q) < 3 := by cases w q <;> decide
    omega

def encode (n : ℕ) (w : Choice) : Code n :=
  ⟨write w (pairs n),write_bound w _⟩

def read (q : Pair) : List Pair → ℕ → Leg
  | [], _ => .x
  | p::l, k => if q=p then
      if k%3 = 0 then .x else if k%3 = 1 then .y else .z
    else read q l (k/3)

def decoder (n : ℕ) (j : Code n) : Choice :=
  fun q => read q (pairs n) j.val

theorem read_write (w : Choice) {l : List Pair} (h : q ∈ l) : read q l (write w l) = w q := by
  induction l with
  | nil => contradiction
  | cons p l ih =>
    rw [write,read]
    by_cases e : q=p
    · rw [ite_eq_left e,←e,Nat.add_mul_mod_self_left]
      cases w q <;> decide
    · rw [ite_eq_right e,show (digit (w p)+3*write w l)/3 = write w l by
        have b : digit (w p)<3 := by cases w p <;> decide
        omega]
      exact ih ((List.mem_cons.mp h).resolve_left e)

theorem decoder_eq (w : Choice) (h : q ∈ pairs n) : decoder n (encode n w) q = w q :=
  read_write w h

theorem coverage (n : ℕ) (j : Code n) : j ∈ catalog n := List.mem_finRange _

theorem length (n : ℕ) : (catalog n).length = 3^(pairs n).length := List.length_finRange

theorem size (hd : n*Population.r n*Population.ell n ≤ d) :
    (catalog n).length ≤ 2^(2*d) := by
  have len : (pairs n).length ≤ n*Population.r n := Dyadic.steps _ _
  have cover := len.trans ((Nat.le_mul_of_pos_right _ (Population.ell_pos n)).trans hd)
  rw [length,pow_mul]
  exact (Nat.pow_le_pow_right (by decide : 0<3) cover).trans
    (Nat.pow_le_pow_left (by decide : 3≤2^2) _)

theorem balanced (h : Balanced z w (pairs n)) : Balanced z (decoder n (encode n w)) (pairs n) := by
  intro l u e
  obtain ⟨q,f⟩ := h l u e
  refine ⟨q,?_⟩
  have eq : ideal z (decoder n (encode n w)) u = ideal z w u := by
    unfold ideal
    congr 1
    apply List.map_congr_left
    intro p hp
    rw [decoder_eq w (show p ∈ pairs n from e ▸ List.mem_append_right l hp)]
  rw [eq]
  exact f

theorem exists_balanced (law : Gains.Law axes z) (hn : 2 ≤ n) :
    ∃ j ∈ catalog n, Balanced z (decoder n j) (pairs n) := by
  obtain ⟨w,ok⟩ := Splits.choose law hn
  exact ⟨encode n w,coverage n _,balanced ok⟩

end ThinMatmul.Aspect.Splits.Mesh
