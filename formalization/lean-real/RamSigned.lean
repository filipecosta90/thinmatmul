import RamPolynomial
import ThinMatmul.PackedRamDyadic

/-! Exact integer products by a single centered power-of-two residue.
One physical cell per entry suffices. Large intermediate gate values
never require bounds as integers. -/
namespace ThinMatmul.WordRAM
open PackedRam (width width_bounds lanes lane_bits blocks blocks_bounds blocks_min rowOrder matrix times)
open Straight (Grid MM)
namespace Signed
open PackedRam.Integer (bits bits_bound center recover magnitude room map_rows)
variable {a b c d e f t C h k z H m v : ℕ}


def modulus (h b H : ℕ) := 2^(max h (bits b H))

theorem legal (h b H : ℕ) : 2 ≤ modulus h b H :=
  (Nat.pow_le_pow_right (by decide : 0 < 2) (by unfold bits;omega : 1 ≤ max h (bits b H)))

theorem width_pow (hv : 0 < v) : width (2^v) = v := by
  have hm : 2 ≤ 2^v := Nat.pow_le_pow_right (by decide : 0 < 2) hv
  apply Nat.le_antisymm
  · unfold PackedRam.width
    exact (Nat.log2_lt (by omega : 2^v-1 ≠ 0)).mpr (by omega)
  exact (Nat.pow_le_pow_iff_right (by decide : 1 < 2)).mp (width_bounds hm).1

theorem bits_fit (hh : 0 < h) (inner : b ≤ 2^(C*h)) (size : H ≤ 2^(C*h)) :
    width (modulus h b H) ≤ (3*C+2)*h := by
  have lim := bits_bound inner size
  rw [modulus,width_pow (by omega),add_mul,mul_assoc]
  omega

theorem one_lane (h b H : ℕ) : lanes h (lengthBits 0 (Monic.data (legal h b H))) = 1 := by
  have hv : 0 < max h (bits b H) := by unfold bits;omega
  have eq : lengthBits 0 (Monic.data (legal h b H)) = max h (bits b H) := by
    rw [Monic.data,len_cons,len_nil,add_zero,Digit.span,add_zero]
    exact width_pow hv
  rw [eq]
  unfold PackedRam.lanes
  exact max_eq_left (Nat.le_of_lt_succ ((Nat.div_lt_iff_lt_mul hv).mpr (by omega : h < 2*max h (bits b H))))

def timesMod (m : ℕ) : ZMod m →+ ZMod m →+ ZMod m where
  toFun x := {
    toFun y := x*y
    map_add' := by simp [mul_add]
    map_zero' := by simp }
  map_add' := by intros;ext;simp [add_mul]
  map_zero' := by ext;simp

def coeff (hm : 2 ≤ m) : Instance (Monic.data hm) where
  op := timesMod m
  input := [1]
  ok := by
    intro i hi j hj
    simp only [Monic.data,List.length_cons,List.length_nil] at hi hj
    obtain rfl : i = 0 := by omega
    obtain rfl : j = 0 := by omega
    let : NeZero m := ⟨by omega⟩
    have h1 : (1 : ZMod m).val = 1 := by
      simpa [Nat.mod_eq_of_lt (show 1 < m from hm)] using ZMod.val_natCast m 1
    simp [source,generator,lookup,Monic.data,timesMod,load,Digit.val,h1]

theorem one_binary {A : Type} [AddCommGroup A] (l : List (Digit A)) (x : Grid a b → A) :
    binary l 1 x = compact l x := by
  have z : blocks (a*b) 1 = a*b := by
    have := blocks_bounds (a*b) (by decide : 0 < 1)
    omega
  rw [binary,stream,z]
  apply same_list (by simp [compact,PackedRam.rowOrder_length])
  intro i hi
  rw [length_tabulate] at hi
  rw [read_cell hi,List.ofFn_succ]
  simp [strands]

def encodeInt (m : ℕ) (x : ℤ) := (x % (m:ℤ)).toNat
def decodeInt (m : ℕ) (x : ℕ) := center m x

theorem encode_data (hm : 2 ≤ m) (x : Grid a b → ℤ) :
    binary (Monic.data hm) 1 (fun i => (x i : ZMod m)) =
      (rowOrder x).map (encodeInt m) := by
  let : NeZero m := ⟨by omega⟩
  rw [one_binary,compact,map_rows]
  apply congrArg rowOrder
  funext i
  have e := congrArg Int.toNat (ZMod.val_intCast (n:=m) (x i))
  simp only [Int.toNat_natCast] at e
  simp only [Monic.data,load,Digit.val,encodeInt,AddMonoidHom.id_apply,mul_zero,zero_add,
    Function.comp_apply]
  exact e

theorem residue (m : ℕ) (x : Grid a b → ℤ) (y : Grid b c → ℤ) :
    matrix (bi (timesMod m)) (fun i => (x i : ZMod m)) (fun i => (y i : ZMod m)) =
      fun i => ((matrix (times ℤ) x y i : ℤ) : ZMod m) := by
  funext i
  simp [matrix,bi,timesMod,times,Int.cast_list_sum,List.map_map,Function.comp_def]

theorem restore (h : ℕ) (x : Grid a b → ℤ) (y : Grid b c → ℤ)
    (hx : ∀ i, (x i).natAbs ≤ H) (hy : ∀ j, (y j).natAbs ≤ H) :
    ((rowOrder (matrix (times ℤ) x y)).map (encodeInt (modulus h b H))).map
      (decodeInt (modulus h b H)) = rowOrder (matrix (times ℤ) x y) := by
  rw [List.map_map,map_rows]
  apply congrArg rowOrder
  funext o
  have small : 2*(matrix (times ℤ) x y o).natAbs < modulus h b H := by
    apply Nat.lt_of_le_of_lt (Nat.mul_le_mul_left 2 (magnitude x y o hx hy))
    rw [← mul_assoc]
    exact (room b H).trans_le (Nat.pow_le_pow_right (by decide) (le_max_right ..))
  have pos := legal h b H
  rw [Function.comp_apply,Function.comp_apply,decodeInt,encodeInt,
    Int.toNat_of_nonneg (Int.emod_nonneg _ (by omega)),recover small]

end Signed
end ThinMatmul.WordRAM
