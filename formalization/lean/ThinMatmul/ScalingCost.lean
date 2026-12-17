import ThinMatmul.Scaling

/-!
The finite bounds needed for the passage to arbitrary N.
The parameter z gives all widths m satisfying m^(2(z+2)) ≤ N^z.
-/
namespace ThinMatmul.Scaling
open ThinMatmul.ScanCost ThinMatmul.PowerFormula
universe u
variable {b k t z i N B r n h d m R c : Nat}

theorem loss (hh : 0 < h) (d : Nat) : (cutoff d h - 1) * h ≤ d := by
  have := Nat.div_mul_le_self (d+h-1) h
  rw [Nat.sub_mul, Nat.one_mul, cutoff]
  omega

theorem expansion (hb : 2 ≤ b) (hh : 0 < h) (fit : 3*d ≤ i*h)
    (terms : R^h ≤ (b*b)^h * b) :
    R^d * (b*b)^(cutoff (1*d) h - 1) ≤ (b*b)^d * b^i := by
  rw [Nat.one_mul]
  apply (Nat.pow_le_pow_iff_left (Nat.ne_of_gt hh)).mp
  rw [Nat.mul_pow, Nat.mul_pow ((b*b)^d) (b^i) h, ← Nat.pow_mul R, Nat.mul_comm d h,
    Nat.pow_mul R, ← Nat.pow_mul (b*b) (cutoff d h - 1)]
  apply Nat.le_trans (Nat.mul_le_mul_right _ (Nat.pow_le_pow_left terms d))
  rw [Nat.mul_pow ((b*b)^h) b d, ← Nat.pow_mul (b*b) h d, Nat.mul_comm h d, Nat.pow_mul (b*b) d h,
    Nat.mul_assoc]
  apply Nat.mul_le_mul_left
  rw [← Nat.pow_two, ← Nat.pow_mul, ← Nat.pow_add, ← Nat.pow_mul]
  apply Nat.pow_le_pow_right (by omega)
  have := loss hh d
  omega

theorem pad (hp : 0 < m) (low : m*r ≤ N) (hn : n = cutoff N m) :
    N ≤ m*n ∧ m*n*r ≤ N*(r+1) := by
  subst n
  constructor
  · rw [Nat.mul_comm]
    exact (cutoff_le_iff hp).mp (Nat.le_refl _)
  · have h : m * cutoff N m ≤ N + m := by
      rw [Nat.mul_comm, cutoff]
      exact Nat.le_trans (Nat.div_mul_le_self _ _) (by omega)
    have := Nat.mul_le_mul_right r h
    grind

theorem pad_area (hp : 0 < m) (low : m*r ≤ N) (hn : n = cutoff N m)
    (hr : 0 < r) :
    m*m*(n*n)*r ≤ N*N*(r+3) := by
  have h := (pad hp low hn).2
  have prod := Nat.mul_le_mul h h
  have := Nat.mul_le_mul_left (N*N) (show 1 ≤ r from hr)
  apply Nat.le_of_mul_le_mul_right _ hr
  grind

theorem pad_rank {P : Nat} (hp : 0 < m) (low : m*r ≤ N) (hn : n = cutoff N m)
    (hr : 0 < r) (p : P*r ≤ m*m*(n*n)*(r+c)) :
    P*r ≤ N*N*(r+(4*c+3)) := by
  have h1 := Nat.mul_le_mul_right (r+c) (pad_area hp low hn hr)
  have h2 := Nat.mul_le_mul_right r p
  have h3 := Nat.mul_le_mul_left (N*N*3*c) (show 1 ≤ r from hr)
  apply Nat.le_of_mul_le_mul_right _ hr
  grind

theorem pad_work {W : Nat} (hp : 0 < m) (low : m*r ≤ N) (hn : n = cutoff N m)
    (hr : 0 < r) (p : W ≤ c*(m*m*(n*n))) :
    W ≤ 4*c*(N*N) := by
  have h1 := pad_area hp low hn hr
  have h2 := Nat.mul_le_mul_left (N*N) (show r+3 ≤ 4*r by omega)
  have h3 := Nat.mul_le_mul_left c (Nat.le_trans h1 h2)
  have := Nat.mul_le_mul_right r p
  apply Nat.le_of_mul_le_mul_right _ hr
  grind

theorem parameters (hb : 2 ≤ b) (ht : 0 < t)
    (low : b^(step t z*i) ≤ N) (hn : n = cutoff N (b^depth t z i)) :
    0 < denominator t z ∧ 3*depth t z i ≤ i*denominator t z ∧
    b^depth t z i * 2^i ≤ N ∧ (b^i*b^i)^t ≤ n ∧ b^i*b^i ≤ n := by
  have p := step_pos (z := z) ht
  have p' : 0 < denominator t z := Nat.mul_pos (by decide) p
  have bound : (b^i*b^i)^t ≤ n := hn ▸ block_side hb low
  refine ⟨p',?_,?_,bound,?_⟩
  · unfold denominator step depth
    grind
  · calc
      _ ≤ b^depth t z i * b^i := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hb _)
      _ ≤ b^(step t z*i) := by
        rw [← Nat.pow_add]
        apply Nat.pow_le_pow_right (by omega)
        have := Nat.mul_le_mul_left i (show 1 ≤ 2*t by omega)
        unfold depth step
        grind
      _ ≤ _ := low
  · have pos : 0 < b^i := Nat.pow_pos (by omega)
    have := Nat.pow_le_pow_right (Nat.mul_pos pos pos) (show 1 ≤ t from ht)
    rw [Nat.pow_one] at this; exact Nat.le_trans this bound

variable {I J R' T O : Type} {K : Type u} (S : Seed K I J R' T O)

structure Finite (b t z L : Nat) : Prop where
  side : 2 ≤ b
  theta : 0 < t
  size : S.N.inputs.size = b*b
  ordinary : S.N.outputs.entries.countP (fun x => !S.mark x) = S.N.inputs.size
  gap : 16^denominator t z * S.N.outputs.entries.countP S.mark ≤ S.N.inputs.size
  cost : S.N.cost ≤ S.N.inputs.size * L
  pos : 0 < L
  right : S.inputs.length ≤ S.wires.length
  output : S.outputs.length ≤ S.wires.length
  terms : S.wires.length ^ denominator t z ≤ (b*b)^denominator t z * b

theorem budget {L : Nat} (f : Finite S b t z L) (hi : start t z ≤ i)
    (low : b^(step t z*i) ≤ N) (hn : n = cutoff N (b^depth t z i)) :
    S.Budget 1 (denominator t z) (depth t z i) n (b^i*b^i) (2^i) L := by
  have hb : 0 < b := Nat.lt_of_lt_of_le (by decide) f.side
  obtain ⟨pos,fit,_,_,small⟩ := parameters f.side f.theta low hn
  obtain ⟨pd,dr,power⟩ := depth_bounds f.theta hi
  have le := Nat.pow_le_pow_left f.side i
  have le' := Nat.mul_le_mul le le
  refine ⟨by decide,pos,by rw [f.size]; exact Nat.mul_pos hb hb,f.ordinary,?_,
    f.cost,f.pos,f.right,f.output,pd,dr,power,le',Nat.le_trans le' small,
    b^i,?_,Nat.mul_le_mul_left _ le,Nat.le_trans (Nat.mul_le_mul_left _ le) small⟩
  · simpa only [Nat.pow_one] using f.gap
  · rw [Seed.terms, f.size]
    exact expansion f.side pos fit f.terms

end ThinMatmul.Scaling
