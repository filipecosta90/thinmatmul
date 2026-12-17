import ThinMatmul.SingleRunWires

/-! Bounds on the actual copy budget, in integer bits. -/
namespace ThinMatmul.SingleRun
open Population (ell ell_pos)
open PackedHistory (Batch width)
open PackedRestriction (wireCount)
variable {n : Nat} {l : List Batch}

def ranks (l : List Batch) := (l.map Batch.M).prod
def price (n : Nat) (l : List Batch) :=
  PackedReserve.cost n (radix n) (columns (radix n) l) l (right n l)
def overhead (n : Nat) (l : List Batch) :=
  537*(l.length*ell n)+22*((3*columns (radix n) l)*ell n)

theorem capacity_all (h : ∀ b ∈ l, b.s ≤ radix n) :
    (radix n)^digits n l ≤ 2^((8+40*ell n)*l.length) * ranks l := by
  induction l with
  | nil => simp [ranks,digits]
  | cons b l ih =>
    have h₁ := (PackedHistory.capacity (radix_size n).1 b
      (Nat.le_trans (PackedHistory.width_spec (radix_size n).1 b).1 (h _ List.mem_cons_self))).2
    have h₂ := ih (fun b hb => h _ (List.mem_cons_of_mem _ hb))
    rw [show digits n (b::l) = width (radix n) b + digits n l from rfl,Nat.pow_add]
    apply Nat.le_trans (Nat.mul_le_mul h₁ h₂)
    rw [List.length_cons,Nat.mul_succ,Nat.pow_add,show ranks (b::l) = b.M*ranks l from rfl]
    rw [Nat.pow_add 2 8,show 2^8=256 by decide,show 2^(40*ell n)=radix n by rfl]
    exact Nat.le_of_eq ((fun (a b c d : Nat) => (show a*b*(c*d)=c*a*(b*d) by ac_rfl)) _ _ _ _)

theorem wire_bits (n : Nat) (l : List Batch) :
    let c := columns (radix n) l
    wireCount (PackedReserve.reserve n (out n l)) c ≤
      2^((20*ell n+2)*(3*c)) * (radix n)^digits n l := by
  dsimp only
  rw [Nat.pow_mul,← wire_left (columns_spec.mpr (Nat.le_refl _))]
  exact wire_bound (bar_bound n l) _

private theorem test_bits (n : Nat) :
    (8*(radix n)^4)^3 = 2^((3+40*ell n*4)*3) := by
  unfold radix
  rw [Nat.pow_mul 2 (3+40*ell n*4),Nat.pow_add,Nat.pow_mul 2 (40*ell n)]

private theorem overhead_bound (n c m : Nat) :
    ((3+40*ell n*4)*3)*m + (20*ell n+2)*(3*c) + (8+40*ell n)*m ≤
      537*(m*ell n)+22*((3*c)*ell n) := by
  have hp := ell_pos n
  have h := Nat.mul_le_mul_right m
    (show (3+40*ell n*4)*3+(8+40*ell n) ≤ 537*ell n by omega)
  have g := Nat.mul_le_mul_right (3*c) (show 20*ell n+2 ≤ 22*ell n by omega)
  rw [Nat.add_mul,Nat.mul_right_comm 537] at h
  rw [Nat.mul_right_comm 22] at g
  rw [← Nat.mul_assoc 537,← Nat.mul_assoc 22]
  omega

theorem price_bound (h : ∀ b ∈ l, b.s ≤ radix n) :
    price n l ≤ 2^(overhead n l)*ranks l := by
  apply Nat.le_trans (PackedRestriction.budget_bound (radix_size n).1 _ _ _)
  rw [test_bits,← Nat.pow_mul]
  apply Nat.le_trans (Nat.mul_le_mul_left _ (wire_bits n l))
  apply Nat.le_trans (Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ (capacity_all h)))
  rw [← Nat.mul_assoc,← Nat.mul_assoc,← Nat.pow_add,← Nat.pow_add]
  exact Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by decide) (overhead_bound _ _ _))

def issued (n I : Nat) (l : List Batch) := ranks l*(I / price n l)

theorem floor_bound {I : Nat} (h : ∀ b ∈ l, b.s ≤ radix n)
    (pos : 0 < price n l) (room : price n l ≤ I) :
    I ≤ 2^(overhead n l+1)*issued n I l := by
  have quotient := Nat.div_add_mod I (price n l)
  have rem := Nat.mod_lt I pos
  have big := Nat.le_mul_of_pos_right (price n l) (Nat.div_pos room pos)
  have e := Nat.mul_le_mul_right (I / price n l) (price_bound h)
  rw [issued,Nat.pow_succ',Nat.mul_assoc 2,← Nat.mul_assoc (2^_)]
  omega

end ThinMatmul.SingleRun
