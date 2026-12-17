import UniformShapeDispatch
set_option autoImplicit false
set_option maxHeartbeats 300000
set_option maxRecDepth 5300
set_option cleanup.letToHave false
namespace ThinMatmul.Aspect.Mesh.Transition
open WordRAM Straight Real
open PackedRam (matrix blocks rowOrder times)
variable {a b c C h W k t d e f H : ℕ} {P : ParserCharge} {T : Tariff} {z : ℝ}
variable {U : Type} [AddCommGroup U] {l : List (Digit U)}

def RingProgram (P : ParserCharge) (T : Tariff) (C h W d e f : ℕ) (valid : Valid l) (z : ℝ) :=
  let t := power P T+3
  (∃ s : Kit C, launch valid W h C d e f t = some s ∧
    Installed P T h W d e f s l.length 0 z) ∧
  ∀ (D : Instance l) (X : Grid d e → U) (Y : Grid e f → U),
    operate valid W h C d e f t D.input (binary l 1 X) (binary l 1 Y) =
      some (binary l 1 (matrix (bi D.op) X Y))

def SignedProgram (P : ParserCharge) (T : Tariff) (C h W d e f H : ℕ) (z : ℝ) :=
  let t := power P T+3
  let valid := Monic.data_valid (Signed.legal h e H)
  (∃ s : Kit C, launch valid W h C d e f t = some s ∧
    Installed P T h W d e f s 1 (32*(d*e+e*f+d*f)) z) ∧
  ∀ (X : Grid d e → ℤ) (Y : Grid e f → ℤ),
    (∀ i, (X i).natAbs ≤ H) → (∀ j, (Y j).natAbs ≤ H) →
    integers W h C H d e f t (rowOrder X) (rowOrder Y) =
      some (rowOrder (matrix (times ℤ) X Y))

theorem ring_price {L : ℕ} (h : (L:ℝ) ≤ rate C k*z) (hz : 0≤z) :
    ((L+0:ℕ):ℝ) ≤ intRate C k*z := by
  rw [Nat.add_zero]
  exact h.trans (mul_le_mul_of_nonneg_right
    (Nat.cast_le.mpr (Nat.le_add_right ..)) hz)

attribute [local irreducible] Mesh.build WordRAM.root Mesh.charge Mesh.power Transition.rate Transition.intRate

theorem Proof.ring (p : Proof P T C h W d e f z)
    (limit : ((envelope C (power P T):ℝ)+1024)*z < W)
    (valid : Valid l) (hs : 0<lengthBits 0 l) (fit : lengthBits 0 l ≤ C*h) :
    RingProgram P T C h W d e f valid z := by
  obtain ⟨v,hit,small,price,out⟩ := p.started valid hs fit
  have den : 0≤z := (Nat.cast_nonneg _).trans p.size
  refine ⟨⟨_,hit,p.stamp v small l.length 0 limit (ring_price price den)⟩,?_⟩
  intro D X Y
  rw [operate,hit,Option.map_some]
  exact congrArg some (out D X Y)

theorem Proof.signed (p : Proof P T (3*C+2) h W d e f z)
    (limit : ((envelope (3*C+2) (power P T):ℝ)+1024)*z < W)
    (left : e ≤ d) (right : e ≤ f) (small : e ≤ 2^(C*h)) (size : H ≤ 2^(C*h)) :
    SignedProgram P T (3*C+2) h W d e f H z := by
  let valid := Monic.data_valid (Signed.legal h e H)
  have fit := (Signed.data_bits h e H).le.trans (Signed.bits_fit p.hh small size)
  have hs : 0<lengthBits 0 (Monic.data (Signed.legal h e H)) := by
    rw [Signed.data_bits];unfold PackedRam.width;omega
  obtain ⟨v,hit,fast,price,out⟩ := p.started valid hs fit
  have one : (Monic.data (Signed.legal h e H)).length = 1 := rfl
  rw [one] at price out
  have high := clock_convert left right p.size price
  refine ⟨⟨_,hit,p.stamp v fast 1 (32*(d*e+e*f+d*f)) limit high⟩,?_⟩
  intro X Y hx hy
  rw [integers,hit,Option.map_some]
  let m := Signed.modulus h e H
  have result := out (Signed.coeff (Signed.legal h e H))
    (fun i => (X i : ZMod m)) (fun i => (Y i : ZMod m))
  rw [Signed.encode_data,Signed.encode_data] at result
  have law : (Signed.coeff (Signed.legal h e H)).op = Signed.timesMod m := rfl
  rw [law,Signed.residue,Signed.encode_data,Signed.data_bits] at result
  exact congrArg some ((congrArg (List.map (Signed.decodeInt m)) result).trans
    (Signed.restore h X Y hx hy))

end ThinMatmul.Aspect.Mesh.Transition
