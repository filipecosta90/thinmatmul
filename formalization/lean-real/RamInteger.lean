import RamSigned
/-! A small-template implementation for exact integer inputs, including
one pass to reduce the inputs and one to center the output. -/
namespace ThinMatmul.WordRAM
open PackedRam (width width_bounds lanes lane_bits blocks blocks_bounds blocks_min rowOrder matrix times)
open Straight (Grid MM)
namespace Signed
open PackedRam.Integer (bits bits_bound center recover magnitude room map_rows)
variable {a b c d e f t C h k z H m v : ℕ}


def solve (F : Program) (p : Chip C) (W h H a b c t d e f : ℕ) (X Y : List ℤ) : List ℤ :=
  let m := modulus h e H
  (F.amplify p W h 1 1 (width m) a b c t d e f [1] (X.map (encodeInt m))
    (Y.map (encodeInt m))).map (decodeInt m)

def Exact (F : Program) (C h H a b c t d e f z k : ℕ) :=
  F.Fits a b c ∧ ∀ W, capacity h C ≤ W → ∃ p : Chip (2*C),
    p.Small h ∧ z + F.elapsed p h 1 1 a b c t + 32*(d*e+e*f+d*f) ≤ k ∧
    ∀ (x : Grid d e → ℤ) (y : Grid e f → ℤ),
      (∀ i, (x i).natAbs ≤ H) → (∀ j, (y j).natAbs ≤ H) →
      solve F p W h H a b c t d e f (rowOrder x) (rowOrder y) =
        rowOrder (matrix (times ℤ) x y)

theorem from_power {F : Program}
    (run : Amplified (Monic.data (legal h e H)) F C h a b c t d e f z k) :
    Exact F C h H a b c t d e f z (k+32*(d*e+e*f+d*f)) := by
  obtain ⟨fit,all⟩ := run
  refine ⟨fit,fun W hw => ?_⟩
  obtain ⟨p,fast,le,compResult⟩ := all W hw
  rw [one_lane] at le compResult
  refine ⟨p,fast,Nat.add_le_add_right le _,?_⟩
  intro x y hx hy
  let m := modulus h e H
  have out := compResult (coeff (legal h e H)) (fun i => (x i : ZMod m)) (fun i => (y i : ZMod m))
  rw [encode_data,encode_data] at out
  have law : (coeff (legal h e H)).op = timesMod m := rfl
  rw [law,residue,encode_data] at out
  have len : lengthBits 0 (Monic.data (legal h e H)) = width m := by
    rw [Monic.data,len_cons,len_nil,add_zero,Digit.span,add_zero]
  rw [len] at out
  exact (congrArg (List.map (decodeInt m)) out).trans (restore h x y hx hy)

theorem Exact.increase {F : Program} {k' : ℕ} (x : Exact F C h H a b c t d e f z k)
    (le : k ≤ k') : Exact F C h H a b c t d e f z k' := by
  obtain ⟨fit,all⟩ := x
  refine ⟨fit,fun W hw => ?_⟩
  obtain ⟨p,fast,time,compResult⟩ := all W hw
  exact ⟨p,fast,time.trans le,compResult⟩

open PackedRam (RoundedRoot)

theorem from_template {D Z r : ℕ} (hh : 0 < h) (budget : 2^(16*h) ≤ d*f) (long : h ≤ f)
    (small : e ≤ 2^(C*h)) (size : H ≤ 2^(C*h)) (x : e ≤ d) (y : e ≤ f)
    (ha : 0 < a) (hc : 0 < c) (rows : RoundedRoot d t a) (inner : e ≤ b^t)
    (cols : RoundedRoot f t c)
    (Q : MM a b c) (good : Q.Correct) (side : area a b c ≤ D*(a*c))
    (work : Q.work ≤ D*(a*c)) (initial : z ≤ Z*(a*c)^r) (power : r ≤ t) :
    Exact (machine Q) (3*C+2) h H a b c t d e f z
      ((rootRate t (3*C+2) D Z * 4 * (3*C+2) + 96) * (d*f)) := by
  have len : lengthBits 0 (Monic.data (legal h e H)) = width (modulus h e H) := by
    rw [Monic.data,len_cons,len_nil,add_zero,Digit.span,add_zero]
  have hs : 0 < lengthBits 0 (Monic.data (legal h e H)) := by
    rw [len];unfold PackedRam.width;omega
  have le := len.le.trans (bits_fit hh small size)
  have same : blocks f (lanes h (lengthBits 0 (Monic.data (legal h e H)))) = f := by
    rw [one_lane]
    have := blocks_bounds f (by decide : 0 < 1)
    omega
  have padded : RoundedRoot (blocks f (lanes h (lengthBits 0 (Monic.data (legal h e H))))) t c :=
    same.symm ▸ cols
  have exec := from_root hh budget long hs le (Monic.data_valid _) ha hc rows inner padded
    Q good side work initial power
  refine (from_power exec).increase ?_
  have limit := blocks_min hh (Nat.mul_le_mul_left (d*f) le |>.trans
    (show d*f*((3*C+2)*h) ≤ (3*C+2)*(d*f)*h from le_of_eq (by ac_rfl)))
  rw [add_mul,mul_assoc _ (3*C+2)]
  apply Nat.add_le_add (Nat.mul_le_mul_left _ limit)
  have := Nat.mul_le_mul_right f x
  have := Nat.mul_le_mul_left d y
  omega

end Signed
end ThinMatmul.WordRAM
