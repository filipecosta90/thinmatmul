import GradeMeterActual

/-! Meter the address divisions, digit classifications and integer
arithmetic of a grade query. A primitive operation on two words is
charged the square of their combined bit length (schoolbook arithmetic).
Ratio pairs are emitted without reducing to lowest terms. -/
set_option autoImplicit false
set_option maxHeartbeats 850000
set_option maxRecDepth 5100
namespace ThinMatmul.IntegralAlgebra.Initial.Replay.GradeMeter

structure Bill (A : Type) where
  out : A
  fee : ℕ

def word (u v : ℕ) := (u.log2+v.log2+8)^2

private theorem mono_log {u v : ℕ} (h : u ≤ v) : u.log2 ≤ v.log2 := by
  by_cases e : u = 0
  · subst u;exact Nat.zero_le _
  exact Nat.le_of_lt_succ ((Nat.log2_lt e).mpr (h.trans_lt (Nat.lt_log2_self)))

theorem word_le {u v a b : ℕ} (h : u ≤ a) (k : v ≤ b) : word u v ≤ word a b :=
  Nat.pow_le_pow_left (Nat.add_le_add_right (Nat.add_le_add (mono_log h) (mono_log k)) _) 2

/-- Four projection/division operations and allowance for record
construction, list reads and output, without multiplying radices. -/
def peel (h : ℕ) : List ℕ → ℕ → Bill (ℕ × List ℕ)
  | [], k => ⟨(k,[]),word k 0⟩
  | a::l, k =>
    let y := peel h l k
    let t := y.out.1 / a
    ⟨(t/(h+1),(t%(h+1)) :: y.out.2),
      y.fee + 8*word y.out.1 a + 8*word t (h+1)⟩

theorem peel_eq (h : ℕ) (l : List ℕ) (k : ℕ) :
    (peel h l k).out = extract h l k ∧
    (peel h l k).out.1 ≤ k ∧
    (peel h l k).out.2.length = l.length ∧
    ∀ a ∈ (peel h l k).out.2, a ≤ h := by
  induction l with
  | nil => simp [peel,extract]
  | cons a l ih =>
    have lt := Nat.mod_lt ((peel h l k).out.1/a) (Nat.succ_pos h)
    simp only [peel,extract,List.length_cons,ih.2.2.1,List.mem_cons]
    refine ⟨by rw [ih.1],(Nat.div_le_self ..).trans ((Nat.div_le_self ..).trans ih.2.1),trivial,?_⟩
    rintro x (rfl | e)
    · exact Nat.le_of_lt_succ lt
    exact ih.2.2.2 x e

theorem peel_fee {h k A N : ℕ} (l : List ℕ) (lt : k ≤ N) (hh : h+1 ≤ A)
    (sm : ∀ x ∈ l, x ≤ A) :
    (peel h l k).fee ≤ (1+16*l.length)*word N A := by
  induction l with
  | nil => simpa [peel] using word_le lt (Nat.zero_le A)
  | cons a l ih =>
    have bound := (peel_eq h l k).2.1.trans lt
    have d := word_le bound (sm a List.mem_cons_self)
    have y := word_le ((Nat.div_le_self (peel h l k).out.1 a).trans bound) hh
    have root := ih (fun x hx => sm x (List.mem_cons_of_mem a hx))
    simp only [peel,List.length_cons,Nat.mul_add,Nat.mul_one,Nat.add_mul] at root ⊢
    omega

/-- A digit query checks the endpoint, subtracts, takes parity, compares,
adds to the count and advances. The same charge covers constructing
the consecutive auxiliary digits from zero. -/
def tally (h p : ℕ) (dir : Bool) : List ℕ → Bill ℕ
  | [] => ⟨0,word h p⟩
  | i::l =>
    let r := tally h p dir l
    ⟨r.out + if flag h p dir i then 1 else 0,
      r.fee + 16*word (i+h+1) (r.out+p+1)⟩

theorem tally_eq (h p : ℕ) (dir : Bool) (l : List ℕ) :
    (tally h p dir l).out = l.countP (flag h p dir) := by
  induction l <;> simp_all [tally,List.countP_cons]

theorem tally_fee {h p A : ℕ} (dir : Bool) (l : List ℕ) (size : l.length ≤ A)
    (hh : h ≤ A) (hp : p ≤ A) (small : ∀ x ∈ l, x ≤ A) :
    (tally h p dir l).fee ≤ (1+16*l.length)*word (2*A+1) (2*A+1) := by
  induction l with
  | nil => simpa [tally] using word_le (show h ≤ 2*A+1 by omega) (show p ≤ 2*A+1 by omega)
  | cons i l ih =>
    have hi := small i List.mem_cons_self
    rw [List.length_cons] at size
    have ct : (tally h p dir l).out ≤ l.length := by
      rw [tally_eq];exact List.countP_le_length
    have b := word_le (show i+h+1 ≤ 2*A+1 by omega)
      (show (tally h p dir l).out+p+1 ≤ 2*A+1 by omega)
    have base := ih (by omega) (fun x hx => small x (List.mem_cons_of_mem i hx))
    simp only [tally,List.length_cons,Nat.mul_add,Nat.mul_one,Nat.add_mul] at base ⊢
    omega

end ThinMatmul.IntegralAlgebra.Initial.Replay.GradeMeter
