import ThinMatmul.BinaryBasis

/-!
# Restriction of a shifted split to a single residue

The operator sample reads coefficients r+h·k. It commutes with both
ordinary maps, including backward substitution. The exchanged quotient
and lift reverse the residue. All identities are over abelian groups.
-/

namespace ThinMatmul.ReaderResidue
open Lean.Grind ThinMatmul.PolynomialSplit ThinMatmul.BinarySplit
universe u
variable {K : Type u} [AddCommGroup K] {h n b c m : Nat}

def pos (r : Fin h) (k : Nat) := r.val + h*k

theorem pos_lt (r : Fin h) (k b : Nat) : pos r k < b*h ↔ k < b := by
  unfold pos
  constructor
  · intro e
    by_cases le : b ≤ k
    · have := Nat.mul_le_mul_left h le
      rw [Nat.mul_comm h b] at this
      omega
    · omega
  · intro e
    have t := Nat.mul_le_mul_left h e
    rw [Nat.mul_succ,Nat.mul_comm h b] at t
    omega

theorem pos_ge (r : Fin h) (k b : Nat) : b*h ≤ pos r k ↔ b ≤ k := by
  have := pos_lt r k b
  omega

theorem pos_reverse (r : Fin h) {k : Nat} (hk : k < b) :
    b*h - 1 - pos r k = pos r.rev (b-1-k) := by
  have u := (pos_lt r k b).mpr hk
  have t := Nat.mul_le_mul_left h hk
  rw [Nat.mul_succ,Nat.mul_comm h b] at t
  have := r.isLt
  unfold pos at *
  rw [Fin.val_rev,Nat.mul_sub,Nat.mul_sub,Nat.mul_one,Nat.mul_comm h b]
  omega

theorem pos_sub (r : Fin h) {k : Nat} (hk : b ≤ k) :
    pos r k - b*h = pos r (k-b) := by
  have u := Nat.mul_le_mul_left h hk
  unfold pos
  rw [Nat.mul_sub,Nat.mul_comm b h]
  omega

def sample (r : Fin h) (x : Poly K) : Poly K := fun k => x (pos r k)
def samples (r : Fin h) (x : Rows K m) : Rows K m := fun i => sample r (x i)

theorem sample_short (r : Fin h) {x : Poly K} (hx : Short (b*h) x) :
    Short b (sample r x) := fun k hk => hx _ ((pos_ge r k b).mpr hk)

theorem sample_shift (r : Fin h) (b : Nat) (x : Poly K) :
    sample r (shift (b*h) x) = shift b (sample r x) := by
  funext k
  simp only [sample,shift,pos_ge]
  split
  · rename_i hk; rw [pos_sub r hk]
  · rfl

theorem sample_step (r : Fin h) (x : Poly K) :
    sample r (shift h x) = shift 1 (sample r x) := by
  simpa using sample_shift r 1 x

omit [AddCommGroup K] in
theorem sample_drop (r : Fin h) (b : Nat) (x : Poly K) :
    sample r (drop (b*h) x) = drop b (sample r x) := by
  funext k
  simp only [sample,drop,pos,Nat.mul_add]
  congr 1
  grind

theorem sample_low (r : Fin h) (x : Poly K) :
    sample r (low h x) = low 1 (sample r x) := by
  funext k
  have hl : pos r k < h ↔ k < 1 := by simpa using pos_lt r k 1
  simp [sample,low,hl]

theorem sample_add (r : Fin h) (x y : Poly K) :
    sample r (x+y) = sample r x + sample r y := rfl

theorem sample_sub (r : Fin h) (x y : Poly K) :
    sample r (x-y) = sample r x - sample r y := rfl

omit [AddCommGroup K] in
theorem samples_cons (r : Fin h) (x : Poly K) (y : Rows K n) :
    samples r (cons x y) = cons (sample r x) (samples r y) := by
  funext i
  cases i using Fin.cases <;> simp [samples]

theorem samples_first (r : Fin h) (x : Poly K) (n : Nat) :
    samples r (first n x) = first n (sample r x) := samples_cons r x 0

theorem sample_combine (r : Fin h) (x : Rows K (n+1)) :
    sample r (combine h n x) = combine 1 n (samples r x) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [combine,sample_add,sample_step,ih,combine]
    rfl

theorem samples_U (r : Fin h) (x : Rows K (n+1)) :
    samples r (U h x) = U 1 (samples r x) := by
  funext i
  simp only [U,samples,sample_sub,sample_step]

theorem samples_backwards (r : Fin h) (x : Rows K n) (e : Poly K) :
    samples r (backwards h n x e) = backwards 1 n (samples r x) (sample r e) := by
  induction n with
  | zero => exact samples_first _ _ _
  | succ n ih =>
    have v := congrFun (ih (tail x)) 0
    simp only [samples] at v
    rw [backwards,samples_cons,sample_add,sample_step,v,ih,backwards]
    rfl

theorem samples_pull (r : Fin h) (x : Rows K (n+1)) :
    samples r (pull h x) = pull 1 (samples r x) := by
  have neg (v : Poly K) : sample r (-v) = -sample r v := rfl
  simp only [pull,samples_backwards,neg,sample_drop,sample_combine,Nat.mul_one]

theorem sample_middle (r : Fin h) (b c : Nat) (x : Poly K) :
    sample r (middle (b*h) (c*h) x) = middle b c (sample r.rev x) := by
  funext k
  simp only [sample,middle,pos_lt,← Nat.add_mul]
  split
  · rw [pos_reverse r (show k < b+c by omega)]
  · rfl

theorem sample_Q (r : Fin h) (b c : Nat) (x : Rows K (n+1)) :
    sample r (Q h (b*h) (c*h) x) = Q 1 b c (samples r.rev x) := by
  rw [Q,sample_middle,sample_combine]
  rfl

theorem sample_pack (r : Fin h) (b c : Nat) (z : Poly K) :
    sample r (pack (b*h) (c*h) 0 0 z) = pack b c 0 0 (sample r.rev z) := by
  funext k
  simp only [sample,pack,← Nat.add_mul,pos_lt,zero_at]
  split
  · rfl
  · split
    · rename_i hk; rw [pos_reverse r hk]
    · rfl

theorem samples_merge (r : Fin h) (q : Poly K) (g : Rows K n) :
    samples r (merge h n q g) = merge 1 n (sample r q) (samples r g) := by
  induction n generalizing q with
  | zero => exact samples_first _ _ _
  | succ n ih =>
    have e (x y : Rows K (n+1)) : samples r (x+y) = samples r x + samples r y := rfl
    have t := sample_drop r 1 q
    rw [Nat.one_mul] at t
    rw [merge,samples_cons,sample_sub,sample_low,sample_step,e,samples_first,ih,t,merge]
    rfl

theorem samples_lift (r : Fin h) (n b c : Nat) (z : Poly K) :
    samples r (lift h n (b*h) (c*h) z) = lift 1 n b c (sample r.rev z) := by
  rw [lift,samples_merge,sample_pack]
  rfl

end ThinMatmul.ReaderResidue
