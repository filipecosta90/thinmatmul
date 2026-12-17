import ThinMatmul.SingleRunBits

/-! Total precision loss, including integer divisions, on the three schedules. -/
namespace ThinMatmul.SingleRun
open Population (ell r ell_pos mesh_size)
open PackedHistory (Batch width)
variable {n d M s I : Nat} {l : List Batch} {gs : Lists}

def loss (n : Nat) (gs : Lists) := (gs.map (fun l => overhead n l+1)).sum

theorem loss_eq (n : Nat) (gs : Lists) :
    loss n gs = 537*(moves gs*ell n)+22*(integers n gs*ell n)+gs.length := by
  induction gs with
  | nil => simp [loss,moves,integers]
  | cons l gs ih =>
    rw [show loss n (l::gs) = (overhead n l+1)+loss n gs by rfl,ih,overhead,
      show moves (l::gs) = l.length+moves gs by simp [moves],
      show integers n (l::gs) = 3*columns (radix n) l + integers n gs by rfl,
      List.length_cons,Nat.add_mul,Nat.add_mul]
    omega

theorem total_loss (a : Three n d M) (hn : 257 ≤ n) (hm : M^2 ≤ n)
    (hd : n*r n*ell n ≤ d) (hu : d ≤ n^5) : loss n a.lists ≤ 10264*d := by
  obtain ⟨x,y,_,z⟩ := three_counts a hn hm hd hu
  rw [loss_eq]
  omega

theorem rank_bits (n : Nat) (l : List Batch) : ranks l ≤ (radix n)^digits n l := by
  induction l with
  | nil => simp [ranks,digits]
  | cons b l ih =>
    have e := (PackedHistory.width_spec (radix_size n).1 b).2.1
    rw [show ranks (b::l) = b.M*ranks l by rfl,
      show digits n (b::l) = width (radix n) b + digits n l from rfl,Nat.pow_add]
    exact Nat.mul_le_mul (Nat.le_trans e (Nat.pow_le_pow_left (Nat.sub_le _ _) _)) ih

theorem price_positive (n : Nat) (l : List Batch) : 0 < price n l := by
  have hb : 2 ≤ radix n := Nat.le_trans (by decide) (radix_size n).1
  have tag : 0 < (PackedDigit.Sum.schedule (radix n)).length := by
    have e := (PackedDigit.Sum.testing_packed_digits _ hb).2 [] (by simp) (by simp)
    simp only [PackedDigit.Sum.test,List.all_nil,ite_true] at e
    have h := List.count_le_length (l := PackedDigit.Sum.schedule (radix n))
      (a := PackedDigit.Sum.residues (radix n) [])
    omega
  have monotone : ∀ a i, left n l a i ≤ 1 * PackedReserve.reserve n (out n l) a i := by
    intro a i
    have p := (positive n l a i).2
    rw [Nat.one_mul,PackedReserve.reserve,PackedReserve.bar]
    unfold out PackedRestriction.plus
    exact Nat.le_trans (Nat.le_sub_one_of_lt (Nat.lt_add_of_pos_right p)) (Nat.le_add_right _ _)
  have e := wire_bound monotone (columns (radix n) l)
  rw [wire_left (columns_spec.mpr (Nat.le_refl _)),Nat.one_pow,Nat.one_mul] at e
  exact Nat.mul_pos (Nat.pow_pos tag) (Nat.lt_of_lt_of_le (Nat.pow_pos (by omega)) e)

def run (n I : Nat) : Lists → Nat
  | [] => I
  | l::gs => run n (issued n I l) gs

def ready (n I : Nat) : Lists → Prop
  | [] => True
  | l::gs => price n l ≤ I ∧ ready n (issued n I l) gs

theorem paid {K : Nat}
    (small : ∀ l ∈ gs, ∀ b ∈ l, b.s ≤ radix n)
    (budget : ∀ l ∈ gs, price n l ≤ 2^K)
    (start : 2^(loss n gs+K) ≤ I) :
    ready n I gs ∧ I ≤ 2^(loss n gs)*run n I gs := by
  induction gs generalizing I with
  | nil => simp [ready,loss,run]
  | cons l gs ih =>
    have base : 2^K ≤ I := Nat.le_trans
      (Nat.pow_le_pow_right (by decide) (Nat.le_add_left _ _)) start
    have ok := Nat.le_trans (budget l List.mem_cons_self) base
    have step := floor_bound (small l List.mem_cons_self) (price_positive _ _) ok
    have e : loss n (l::gs) = (overhead n l+1)+loss n gs := rfl
    rw [e,Nat.add_assoc,Nat.pow_add] at start
    obtain ⟨r,b⟩ := ih (fun l hl => small l (List.mem_cons_of_mem _ hl))
      (fun l hl => budget l (List.mem_cons_of_mem _ hl))
      (Nat.le_of_mul_le_mul_left (Nat.le_trans start step) (Nat.two_pow_pos _))
    refine ⟨⟨ok,r⟩,?_⟩
    rw [e,Nat.pow_add,Nat.mul_assoc,run]
    exact Nat.le_trans step (Nat.mul_le_mul_left _ b)

end ThinMatmul.SingleRun
