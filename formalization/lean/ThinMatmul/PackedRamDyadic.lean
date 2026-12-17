import ThinMatmul.PackedRamInteger
import ThinMatmul.PackedRamEncoding

/-!
# The single power-of-two modulus in Appendix K

All intermediate gates run in Fin (2^v). Only the final answer needs
an integer magnitude bound. This applies the packed evaluator directly,
including the last partly occupied group of columns.
-/
namespace ThinMatmul.PackedRam.Integer
open Lean.Grind
attribute [local instance] Ring.intCast
variable {M m P H v w g : Nat}

/-- The minimum positive word width, also when m H² = 0. -/
def bits (m H : Nat) := (2*m*H^2).log2 + 1

theorem room (m H : Nat) : 2*m*H^2 < 2^bits m H := Nat.lt_log2_self

theorem minimal (pos : 0 < v) (ok : 2*m*H^2 < 2^v) : bits m H ≤ v := by
  unfold bits
  by_cases h : 2*m*H^2 = 0
  · rw [h]; exact pos
  · exact (Nat.log2_lt h).mpr ok

theorem bits_bound {a b : Nat} (inner : m ≤ 2^a) (mag : H ≤ 2^b) :
    bits m H ≤ 2 + a + 2*b := by
  apply minimal (by omega)
  have f := Nat.mul_le_mul (Nat.mul_le_mul_left 2 inner) (Nat.pow_le_pow_left mag 2)
  apply Nat.lt_of_le_of_lt f
  rw [← Nat.pow_mul, Nat.mul_comm b 2, Nat.mul_assoc,← Nat.pow_add,
    show 2+a+2*b = (a+2*b)+2 by omega,Nat.pow_add 2 (a+2*b) 2]
  have p := Nat.two_pow_pos (a+2*b)
  omega

def residueEncoding (v : Nat) : Encoding (Fin (2^v)) v where
  encode := id
  weight := digitWeight 1
  read x := by
    rw [id_eq,digit_read, Nat.mod_eq_of_lt x.isLt, Ring.zsmul_eq_intCast_mul, Semiring.mul_one]
    apply Fin.ext
    have a := canonical (p := 2^v) (x.val:Int)
    rw [Int.emod_eq_of_lt (by omega) (by exact Int.ofNat_lt.mpr x.isLt)] at a
    exact Int.ofNat_inj.mp a

theorem magnitude (X : Cell M m → Int) (Y : Cell m P → Int) (o : Cell M P)
    (hx : ∀ i, (X i).natAbs ≤ H) (hy : ∀ j, (Y j).natAbs ≤ H) :
    (matrix (times Int) X Y o).natAbs ≤ m*H^2 := by
  have estimate (l : List (Fin m)) :
      (l.map (fun k => X (o.1,k) * Y (k,o.2))).sum.natAbs ≤ l.length * H^2 := by
    induction l with
    | nil => simp
    | cons k l ih =>
      rw [List.map_cons,List.sum_cons,List.length_cons,Nat.succ_mul,Nat.add_comm _ (H^2)]
      refine Nat.le_trans (Int.natAbs_add_le _ _) (Nat.add_le_add ?_ ih)
      rw [Int.natAbs_mul,Nat.pow_two]
      exact Nat.mul_le_mul (hx _) (hy _)
  have h := estimate (List.finRange m)
  rw [List.length_finRange] at h
  exact h

def decode (v : Nat) (z : Fin (2^v)) := center (2^v) z.val

theorem direct (X : Cell M m → Int) (Y : Cell m P → Int)
    (hx : ∀ i, (X i).natAbs ≤ H) (hy : ∀ j, (Y j).natAbs ≤ H) (o : Cell M P) :
    let R := Fin (2^bits m H)
    decode (bits m H) (matrix (times R) (castArray R X) (castArray R Y) o) =
      matrix (times Int) X Y o := by
  dsimp only
  rw [cast_matrix,decode,canonical]
  apply recover
  apply Nat.lt_of_le_of_lt _ (room m H)
  rw [Nat.mul_assoc]
  exact Nat.mul_le_mul_left 2 (magnitude X Y o hx hy)

theorem map_rows {U V : Type} (f : U → V) (x : Cell M P → U) :
    (rowOrder x).map f = rowOrder (f ∘ x) := by
  simp only [rowOrder,concatenate,List.map_flatten,List.map_ofFn,Function.comp_def]

theorem packed (hg : 0 < g) (hw : 0 < w)
    (l : Program (Fin (2^bits m H)) (Cell M m ⊕ Cell m (blocks P g)))
    (out : Cell M (blocks P g) → Nat)
    (ok : ∀ A B o, scalarOutput l out A B o = matrix (times (Fin (2^bits m H))) A B o)
    (X : Cell M m → Int) (Y : Cell m P → Int)
    (hx : ∀ i, (X i).natAbs ≤ H) (hy : ∀ j, (Y j).natAbs ≤ H) :
    let R := Fin (2^bits m H)
    let Z := tupleOutput (residueEncoding (bits m H)) w l out
      (left g (castArray R X)) (adjacent g (castArray R Y))
    (writeRows P Z).map (decode (bits m H)) = rowOrder (matrix (times Int) X Y) := by
  dsimp only
  rw [packed_scalar _ hg hw l out ok,map_rows]
  exact congrArg rowOrder (funext (direct X Y hx hy))

end ThinMatmul.PackedRam.Integer
