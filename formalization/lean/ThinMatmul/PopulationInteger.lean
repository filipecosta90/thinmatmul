import ThinMatmul.PopulationFunding

/-!
Integer form of both size inequalities. Restore all the temporary
copy digits. The resulting common side is at least 2^(n^9), and
cropping the width to this side preserves the square-width bound.
-/
namespace ThinMatmul.Population
open Lean.Grind OrderedRing Gains ThinMatmul.Dyadic
universe v
variable {K : Type v} [Field K] [LE K] [LT K] [Std.IsLinearOrder K]
  [Std.LawfulOrderLT K] [OrderedRing K]
variable {n : Nat}

def massX (n : Nat) := copies n * (side n * side n)
def lossBits (n : Nat) := 2000*n^2*r n
def widthBits (n : Nat) := 32*(r n*n^8)

theorem initial_volume (n : Nat) :
    reserved n * (volume (start n)*(2^n)^(2*n^8)) =
      2^(3*baseBits n+2*n^9) := by
  have e : (2^n)^(2*n^8) = 2^(2*n^9) := by
    rw [← Nat.pow_mul,show n*(2*n^8) = 2*n^9 by grind]
  rw [volume,e,← Nat.mul_assoc,← Nat.mul_assoc,← Nat.mul_assoc,restore]
  change 2^baseBits n * 2^baseBits n * 2^baseBits n * 2^(2*n^9) = _
  simp only [← Nat.pow_add]
  congr 1
  omega

theorem restored_volume (n : Nat) : reserved n * volume (finishDots n) = massX n := by
  unfold massX volume copies side
  grind

theorem loss_le_base (hn : 257 ≤ n) : lossBits n ≤ baseBits n := by
  have q := Nat.le_trans (root_size hn).2.1 (weight_one n)
  rw [baseBits,Nat.mul_assoc 8192,lossBits,show 2000*n^2*r n = 2000*(n*(n*r n)) by grind]
  omega

theorem integer_volume (L : Log K) (hn : 257 ≤ n) :
    0 < copies n ∧ 0 < side n ∧ copies n ≤ 2^baseBits n ∧
    2^(3*baseBits n+2*n^9) ≤ massX n * 2^lossBits n ∧
    massX n ≤ 2^(3*baseBits n+2*n^9) := by
  have h := funded_start L hn
  obtain ⟨out,le,lo,hi,_⟩ := estimates L (by omega) (parameter_limits hn) h
  have hc : 0 < (finishDots n).copies := out.copies_pos
  have hs : 0 < (finishDots n).side := out.side_pos
  have ct : 0 < reserved n := Nat.pow_pos (by decide)
  have cp : copies n ≤ 2^baseBits n :=
    Nat.le_trans (Nat.mul_le_mul_left _ le) (Nat.le_of_eq (restore n))
  refine ⟨Nat.mul_pos ct hc,hs,cp,?_⟩
  let startSize := volume (start n)*(2^n)^(2*n^8)
  let finalSize := volume (finishDots n)
  have hi' : L.ln (startSize:K)-L.ln (finalSize:K) ≤ (lossBits n:K)*L.ln 2 :=
    Std.le_trans hi (dimension_bits L hn)
  have lo' : 0 ≤ L.ln (startSize:K)-L.ln (finalSize:K) := lo
  have pi : 0 < startSize := Nat.mul_pos (Nat.mul_pos
    (Nat.mul_pos h.copies_pos h.side_pos) h.side_pos) (Nat.pow_pos (Nat.pow_pos (by decide)))
  have pf : 0 < finalSize := Nat.mul_pos (Nat.mul_pos hc hs) hs
  have pe : 0 < 2^lossBits n := Nat.pow_pos (by decide)
  have upper : finalSize ≤ startSize :=
    cast_le_iff.mp (log_reflect L (cast_pos pf) (cast_pos pi) (by grind))
  have lower : startSize ≤ finalSize*2^lossBits n := by
    apply (cast_le_iff (K:=K)).mp
    apply log_reflect L (cast_pos pi) (cast_pos (Nat.mul_pos pf pe))
    rw [Semiring.natCast_mul finalSize,log_mul L (cast_pos pf) (cast_pos pe),log_binary]
    grind
  rw [← initial_volume,← restored_volume, Nat.mul_assoc (reserved n) (volume (finishDots n))]
  exact ⟨Nat.mul_le_mul_left _ lower,Nat.mul_le_mul_left _ upper⟩

theorem side_lower (L : Log K) (hn : 257 ≤ n) : 2^(n^9) ≤ side n := by
  obtain ⟨_,_,hc,e,_⟩ := integer_volume L hn
  have q := loss_le_base hn
  have h : 2^(baseBits n+lossBits n) * (2^(n^9)*2^(n^9)) ≤
      2^(baseBits n+lossBits n) * (side n * side n) := by
    have he := Nat.mul_le_mul_right (side n*side n) hc
    have lo := Nat.le_trans e (Nat.mul_le_mul_right (2^lossBits n) he)
    apply Nat.le_trans _ (show 2^(3*baseBits n+2*n^9) ≤ _ from
      Nat.le_trans lo (Nat.le_of_eq (by rw [Nat.pow_add]; grind)))
    rw [← Nat.pow_add,← Nat.pow_add]
    exact Nat.pow_le_pow_right (by decide) (by omega)
  have hs := Nat.le_of_mul_le_mul_left h (Nat.pow_pos (by decide))
  by_cases hz : side n < 2^(n^9)
  · have contra := Nat.mul_lt_mul_of_lt_of_le hz (Nat.le_of_lt hz) (Nat.pow_pos (by decide))
    omega
  · omega

theorem raw_width (L : Log K) (hn : 257 ≤ n) :
    2^(n^9) ≤ (finishDots n).width^2 * 2^widthBits n := by
  have hi := funded_start L hn
  obtain ⟨out,_,_,_,hw⟩ := estimates L (by omega) (parameter_limits hn) hi
  have p := (mesh_size hn).1
  have le := (root_size hn).2.2
  have hn' := cast_le (K:=K) le
  rw [Semiring.natCast_mul] at hn'
  have h₀ := cast_le (K:=K) (show n^8 ≤ r n*n^8 by
    simpa using Nat.mul_le_mul_right (n^8) p)
  rw [Semiring.natCast_mul] at h₀
  let m := ((n^8:Nat):K)
  let R := (r n:K)
  have q : 0 ≤ R*m := mul_nonneg natCast_nonneg natCast_nonneg
  have h2 := (log_two L).1
  have hz := mul_le_mul_of_nonneg_left h2 q
  have w := hi.width
  unfold needed reserve at w
  have cr : 0 ≤ ceiling L n := log_nat_nonneg L (Nat.mul_pos (by decide) p)
  have nn : (0:K) ≤ n := natCast_nonneg
  have nd : (0:K) ≤ m := natCast_nonneg
  have q₁ := mul_nonneg (show 0 ≤ 165*(n:K)+6*m by grind) (show 0 ≤ L.ln 2 by grind)
  have q₂ := mul_nonneg nd cr
  have hcost : costBound L n (20*ell n) (n^8) ≤ L.ln ((start n).width:K) := by
    unfold m at *
    grind
  have hW : 0 < (finishDots n).width := out.width_pos
  have pe : 0 < 2^widthBits n := Nat.pow_pos (by decide)
  apply (cast_le_iff (K:=K)).mp
  apply log_reflect L (cast_pos (Nat.pow_pos (by decide))) (cast_pos (Nat.mul_pos (Nat.pow_pos hW) pe))
  rw [log_binary,Semiring.natCast_mul,log_mul L (cast_pos (Nat.pow_pos hW)) (cast_pos pe),
    log_nat_pow L hW, log_binary, widthBits, Semiring.natCast_mul 32,Semiring.natCast_mul,
    show ((32:Nat):K) = 32 by grind,show ((2:Nat):K) = 2 by grind,
    show n^9 = n^8*n by grind,Semiring.natCast_mul]
  change L.ln ((start n).width:K) + m*((n:K)*L.ln 2)/2 ≤
    L.ln ((finishDots n).width:K)+m+(n:K)*R+2*m*(2+R)+costBound L n (20*ell n) (n^8) at hw
  change m*(n:K)*L.ln 2 ≤ 2*L.ln ((finishDots n).width:K)+32*(R*m)*L.ln 2
  change (n:K)*R ≤ m at hn'
  change m ≤ R*m at h₀
  rw [show 2*m*(2+R) = 4*m+2*(R*m) by grind] at hw
  rw [Semiring.mul_assoc,Semiring.mul_assoc 32]
  rw [show R*m*(1/2) = R*m/2 by grind] at hz
  grind

theorem cropped_width (L : Log K) (hn : 257 ≤ n) :
    width n ≤ side n ∧ 2^(n^9) ≤ width n^2 * 2^widthBits n := by
  refine ⟨Nat.min_le_right _ _,?_⟩
  unfold width
  by_cases h : (finishDots n).width ≤ side n
  · rw [Nat.min_eq_left h]
    exact raw_width L hn
  · rw [Nat.min_eq_right (by omega)]
    have e := side_lower L hn
    have hp : 0 < side n := Nat.lt_of_lt_of_le (Nat.pow_pos (by decide)) e
    have he : side n ≤ side n^2 := by simpa using Nat.pow_le_pow_right hp (by decide : 1 ≤ 2)
    exact Nat.le_trans (Nat.le_trans e he) (by
      simpa using Nat.mul_le_mul_left (side n^2) (show 1 ≤ 2^widthBits n from Nat.pow_pos (by decide)))

end ThinMatmul.Population
