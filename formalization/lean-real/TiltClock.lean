import TiltGenerate
import RamBoundary

/-! Run the generated arithmetic circuit, counting the full search
at initialization and even once per wire query. -/
set_option autoImplicit false
set_option maxHeartbeats 900000
set_option maxRecDepth 5500
namespace ThinMatmul.WordRAM
open Real Cascade Straight PackedRam Cascade.Compile.Guarded.First
variable {a b c d e f k h C t L : ℕ} {U : Type} [AddCommGroup U] {l : List (Digit U)}
variable {x y w ρ Δ : ℝ}

def BoundaryMeter (C h d e f k : ℕ) (l : List (Digit U)) (Q : MM a b c) (price : ℕ) (cost : ℝ) :=
  ∀ eq : DecidableEq Q.W,
    let u : Named a b c := ⟨Q,eq⟩
    Tape.read u.tape = some (machine Q) ∧ u.emit.Fits a b c ∧
    u.tape.length < 2^u.bits ∧ (∀ z ∈ u.tape, z < 2^u.bits) ∧
    ∀ W, capacity h C ≤ W → ∃ p : Chip (2*C), p.Small h ∧
      ((u.charge price price + u.emit.elapsed p h 1 l.length a b c (k+3):ℕ):ℝ) ≤ cost ∧
      ∀ (D : Instance l) (X : Grid d e → U) (Y : Grid e f → U),
        u.emit.amplify p W h 1 l.length (lengthBits 0 l) a b c (k+3) d e f
          D.input (binary l 1 X) (binary l 1 Y) = binary l 1 (matrix (bi D.op) X Y)

def rootPrice (k : ℕ) := Named.price 1 (4^k)

theorem WideRun.meter {Q : MM a b c} {fee : ℕ}
    (r : WideRun C h d e f (k+3) (rootPrice k) l Q w)
    (ok : Q.Correct) (ha : 0<a) (hb : 0<b) (hc : 0<c)
    (p : fee ≤ (a*c+b+2)^k) : BoundaryMeter C h d e f k l Q fee w := by
  have ar : area a b c ≤ Q.work := (all_areas ok ha hb hc).trans (by unfold Bilinear.work;omega)
  have outer : a*c ≤ Q.work := (le_max_right _ _).trans ar
  have inner : b ≤ Q.work := (Nat.le_mul_of_pos_left b ha).trans
    ((le_max_left ..).trans ((le_max_left ..).trans ar))
  have cost : fee ≤ 4^k * Q.work^k := by
    rw [← mul_pow]
    exact p.trans (Nat.pow_le_pow_left (by omega) _)
  intro eq u
  obtain ⟨load,fit,len,range,run⟩ := r eq
  refine ⟨load,fit,len,range,?_⟩
  intro W hw
  obtain ⟨chip,small,_,billed,correct⟩ := run W hw
  exact ⟨chip,small,billed k _ _ _ le_rfl le_rfl cost cost,correct⟩

end ThinMatmul.WordRAM
