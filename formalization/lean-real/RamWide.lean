import RamNamedBill
import StraightFlatten
import RamThinRun

/-! Without grouping columns the same chip applies to every format.
The three flattening inequalities absorb the whole address space into
the arithmetic bound, also after taking a fixed tensor power.
The supplied arithmetic program goes straight to a tape. The price
below counts each query to its wire representation and admits a
separate cost for constructing that representation. -/
namespace ThinMatmul.WordRAM
open Real Cascade Straight PackedRam
noncomputable section

variable {a b c d e f h t N : ℕ} {x y u v ρ ε δ R K A B γ : ℝ}


variable {C Z : ℕ} {U : Type} [AddCommGroup U] {l : List (Digit U)}

def wideRate (C t Z : ℕ) :=
  Z + (early (2*C) + 128*(1+C*C)) + (128+5*unitCost (2*C)) * (11+10*t)

def WideRun (C h d e f t Z : ℕ) (l : List (Digit U)) (Q : MM a b c) (cost : ℝ) : Prop :=
  ∀ eq : DecidableEq Q.W,
    let u : Named a b c := ⟨Q,eq⟩
    Tape.read u.tape = some (machine Q) ∧ u.emit.Fits a b c ∧
    u.tape.length < 2^u.bits ∧ (∀ z ∈ u.tape, z < 2^u.bits) ∧
    ∀ W, capacity h C ≤ W → ∃ p : Chip (2*C), p.Small h ∧
      (∀ z ≤ Z*Q.work^t, ((z + u.emit.elapsed p h 1 l.length a b c t:ℕ):ℝ) ≤ cost) ∧
      (∀ k G init query : ℕ, k+3 ≤ t → Named.price 1 G ≤ Z →
        init ≤ G*Q.work^k → query ≤ G*Q.work^k →
        ((u.charge init query + u.emit.elapsed p h 1 l.length a b c t:ℕ):ℝ) ≤ cost) ∧
      ∀ (D : Instance l) (X : Grid d e → U) (Y : Grid e f → U),
        u.emit.amplify p W h 1 l.length (lengthBits 0 l) a b c t d e f
          D.input (binary l 1 X) (binary l 1 Y) = binary l 1 (matrix (bi D.op) X Y)

theorem power_cost {F : Program} {p : Chip (2*C)} {n z : ℕ}
    (hh : 0 < h) (budget : 2^(16*h) ≤ d*f)
    (hs : 0 < lengthBits 0 l) (size : lengthBits 0 l ≤ C*h)
    (rows : d ≤ a^t) (cols : f ≤ c^t) (fast : p.Small h)
    (price : F.width a b c ≤ n) (setup : z ≤ Z*n^t) :
    z + F.elapsed p h 1 l.length a b c t ≤ wideRate C t Z * n^t := by
  have ar := (max_le_iff.mp price).2
  have ap := area_power ar t
  have out : d*f ≤ n^t := (Nat.mul_le_mul rows cols).trans ((le_max_right ..).trans ap)
  have init := setup
  have overhead := setup_amortized hh budget hs size _ (len_bound l).1 fast
  have data := lanes_pos h (lengthBits 0 l)
  have grouped : blocks f (lanes h (lengthBits 0 l)) ≤ f :=
    blocks_min data (Nat.le_mul_of_pos_right _ data)
  have pre : p.init.time h + 128 * (1+(1*l.length)*(1*l.length)) ≤
      (early (2*C) + 128*(1+C*C)) * n^t := by
    refine le_trans ?_ (overhead.trans (Nat.mul_le_mul_left _
      ((Nat.mul_le_mul_left d grouped).trans out)))
    gcongr <;> exact data
  have total := Nat.add_le_add (ticks_bound price t) (Nat.mul_le_mul_left 10 ap)
  rw [← add_mul,show 1+10*t+10 = 11+10*t by omega] at total
  rw [Program.elapsed,wideRate,add_mul,add_mul Z,← add_assoc,mul_assoc (128+_)]
  exact Nat.add_le_add (Nat.add_le_add init pre) (Nat.mul_le_mul (chip_slot fast) total)

theorem wide_run (hh : 0 < h) (budget : 2^(16*h) ≤ d*f) (f₀ : 0 < f)
    (hs : 0 < lengthBits 0 l) (size : lengthBits 0 l ≤ C*h) (ok : Valid l)
    (ha : 0 < a) (hb : 0 < b) (hc : 0 < c)
    (rows : d ≤ a^t) (inner : e ≤ b^t) (cols : f ≤ c^t)
    (Q : MM a b c) (good : Q.Correct) (limit : (Q.work:ℝ)^t ≤ x) (Z : ℕ) :
    WideRun C h d e f t Z l Q (wideRate C t Z * x) := by
  intro eq u
  refine ⟨u.loaded,u.fits,u.fits_bits.1,u.fits_bits.2,?_⟩
  intro W hw
  have big : 0 < C := Nat.pos_of_mul_pos_right (hs.trans_le size)
  have shape : lengthBits 1 (layout l 1) ≤ 2*C*h := by
    refine (len_bound _).2.trans ?_
    rw [bits_layout,one_mul,mul_assoc]
    exact Nat.mul_le_mul_left _ size
  have space : Room h (2*C) W :=
    room_of_capacity hh (by omega) (by rw [← mul_assoc];exact hw)
  obtain ⟨p,small,correct⟩ := compile space shape (layout_valid l 1 ok)
  have ar := all_areas good ha hb hc
  have price : u.emit.width a b c ≤ Q.work := by
    rw [u.width]
    exact max_le le_rfl (ar.trans (by unfold Bilinear.work; omega))
  have bound (z : ℕ) (hz : z ≤ Z*Q.work^t) :
      ((z + u.emit.elapsed p h 1 l.length a b c t:ℕ):ℝ) ≤ wideRate C t Z * x := by
    have charge := power_cost hh budget hs size rows cols small price hz
    have r := (Nat.cast_le (α:=ℝ)).mpr charge
    push_cast at r ⊢
    exact r.trans (mul_le_mul_of_nonneg_left limit (by positivity))
  refine ⟨p,small,bound,?_,?_⟩
  · intro k G init query depth large gen obs
    have ap : 0 < area a b c := lt_of_lt_of_le (Nat.mul_pos ha hc) (le_max_right ..)
    have pos : 0 < Q.work := ap.trans_le (ar.trans (by unfold Bilinear.work; omega))
    apply bound
    exact (u.polynomial (D:=1) (by simpa using price) pos gen obs).trans
      (Nat.mul_le_mul large (Nat.pow_le_pow_right pos depth))
  · rw [u.emitted]
    exact fun D X Y => amplify_correct D correct hs (by decide) f₀ ha hc Q good t rows inner
      (by simpa [blocks] using cols) X Y

end
end ThinMatmul.WordRAM
