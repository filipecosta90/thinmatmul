import RamFlatPass

/-! Explicit generation of the two separated binary mask families for
narrow panels. The priced operations are materializing a binary word
and scanning both words of each distance test. -/
namespace ThinMatmul.WordRAM.Flat.Masks
open Panel DisjointRecovery
variable {n m t : ℕ}

def pick : ℕ → List (Mask n) → List (Mask n) × ℕ
  | 0, _ => ([],0)
  | _+1, [] => ([],0)
  | k+1, x::l =>
    let r := pick k ((x::l).filter fun y => !(bad x y))
    (x::r.1,(x::l).length+r.2)

theorem pick_spec (k : ℕ) (l : List (Mask n)) :
    (pick k l).1 = greedy k l ∧ (pick k l).2 ≤ k*l.length := by
  induction k generalizing l with
  | zero => simp [pick,greedy]
  | succ k ih =>
    cases l with
    | nil => simp [pick,greedy]
    | cons x l =>
      obtain ⟨v,b⟩ := ih ((x::l).filter fun y => !(bad x y))
      rw [pick,greedy,Nat.succ_mul,add_comm (k*(x::l).length)]
      exact ⟨congrArg (x::·) v, Nat.add_le_add_left
        (b.trans (Nat.mul_le_mul_left _ (List.length_filter_le ..))) _⟩

def draw (m : ℕ) (size : t = 16*m) : List (Mask t) × ℕ := by
  have esize : t = 8*m + 8*m := by omega
  clear size
  subst t
  let r := pick (2^m) (Panel.binary (8*m))
  exact (r.1.map paired,r.2)

theorem draw_spec (pos : 0 < m) (size : t = 16*m) :
    (draw m size).1 = (maskCode m pos size).1 ∧ (draw m size).2 ≤ (2^m)^9 := by
  have w : t = 8*m + 8*m := by omega
  subst w
  obtain ⟨eq,le⟩ := pick_spec (2^m) (Panel.binary (8*m))
  rw [Panel.binary_length,show 2^(8*m) = (2^m)^8 by rw [Nat.mul_comm 8 m,pow_mul],← pow_succ'] at le
  exact ⟨congrArg (List.map paired) eq,le⟩

/-- Charge for one invocation of draw, including the full binary tree
and its output, allowing quadratic overhead per comparison for
list storage and arithmetic on counters of at most 8m+1 bits. -/
def price (m : ℕ) := 256 * (m+1)^2 *
  (2^(8*m)+2^m+1+(pick (2^m) (Panel.binary (8*m))).2)

theorem price_bound (m : ℕ) : price m ≤ 1024 * (2^m)^11 := by
  have one : 1 ≤ 2^m := Nat.two_pow_pos _
  have val : m+1 ≤ 2^m := Nat.lt_two_pow_self
  have big (k : ℕ) (h : k ≤ 9) := Nat.pow_le_pow_right one h
  have le := (pick_spec (2^m) (Panel.binary (8*m))).2
  rw [Panel.binary_length,show 2^(8*m) = (2^m)^8 by rw [Nat.mul_comm 8 m,pow_mul],← pow_succ'] at le
  change (pick (2^m) (Panel.binary (8*m))).2 ≤ (2^m)^9 at le
  rw [price,show 2^(8*m) = (2^m)^8 by rw [Nat.mul_comm 8 m,pow_mul]]
  apply le_trans _ (show 256*(2^m)^2*(4*(2^m)^9) = 1024 * (2^m)^11 by ring).le
  apply Nat.mul_le_mul (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left val 2))
  have h := big 1 (by decide)
  rw [pow_one] at h
  have := big 8 (by decide)
  omega

end ThinMatmul.WordRAM.Flat.Masks

namespace ThinMatmul.WordRAM.Flat.Masks
open Panel
set_option exponentiation.threshold 262144

/-- Both actual calls in the large-width case of Straight.narrow. -/
def both (v : ℕ) : ℕ :=
  if v<4 then 0 else price (v.log2+1)+price (32*(16*(v.log2+1)))

theorem both_bound {v a : ℕ} (ha : v^262144 ≤ a) :
    both v ≤ 2048*a^11 := by
  unfold both
  split
  · omega
  rename_i hv
  have base : 2 ≤ v.log2 := Nat.le_of_not_lt (fun h =>
    hv ((Nat.log2_lt (by omega : v≠0)).mp h))
  let m := v.log2+1
  let t := 16*m
  let d := 512*t
  let p := 2^32
  let Q := p^t
  let s := p^(d/2)
  have fit : Q*s*v ≤ v^262144 := batch_fit (n:=v) (p:=p) (m:=m) (d:=d) (t:=t)
    rfl base rfl rfl rfl rfl rfl
  have sp : 0 < s := Nat.pow_pos (Nat.pow_pos (by decide))
  have q : 2^(32*t) ≤ a := by
    rw [pow_mul]
    exact (Nat.le_mul_of_pos_right _ sp).trans
      ((Nat.le_mul_of_pos_right _ (by omega : 0<v)).trans (fit.trans ha))
  have left := price_bound m |>.trans (Nat.mul_le_mul_left _
    (Nat.pow_le_pow_left ((Nat.pow_le_pow_right (by decide : 0<2) (by unfold t;omega)).trans q) 11))
  have right := price_bound (32*t) |>.trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left q 11))
  exact (Nat.add_le_add left right).trans_eq (by ring)

end ThinMatmul.WordRAM.Flat.Masks
