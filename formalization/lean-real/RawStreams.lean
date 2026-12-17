import RawBits
import RawResult
import VectorResult

/-! Bit probes for finite positions and the labels carried by them.
The charge per comparison allows the whole stored field to be read.
Copying fields and stepping through their two delimiters is included. -/
set_option autoImplicit false
set_option maxHeartbeats 450000
namespace ThinMatmul.RawPort
open WireNames Transpose Cascade.Compile
open WordRAM.Flat.Physical (compare_spec)
variable {n z d a : ℕ}

def probeFee (m : ℕ) := 4*((m+10)*(m+2)+2)

theorem probe_poly {f : ℕ → ℕ} (h : Poly f) : Poly (fun i => probeFee (f i)) :=
  (Poly.constant 4).mul (((h.add (Poly.constant 10)).mul (h.add (Poly.constant 2))).add
    (Poly.constant 2))

theorem probe_mono (h : n ≤ z) : probeFee n ≤ probeFee z := by
  unfold probeFee
  gcongr

theorem compare_word (x y : List (Fin n)) (small : y.length ≤ n) :
    let run := WordRAM.Flat.Physical.compare (pack (x.map Fin.val)) (pack (y.map Fin.val))
    (run.1 = true ↔ x = y) ∧ run.2 ≤ probeFee n := by
  let h := compare_spec (pack (x.map Fin.val)) (pack (y.map Fin.val))
  refine ⟨h.1.trans ⟨fun e => ?_,fun e => by rw [e]⟩,
    h.2.trans (Nat.mul_le_mul_left _ (Nat.succ_le_succ ?_))⟩
  · have i : Function.Injective (Fin.val : Fin n → ℕ) := Fin.val_injective
    exact List.map_injective_iff.mpr i (parse_pack e)
  · apply le_trans (pack_size (m:=n) _ ?_)
    · rw [List.length_map]
      exact Nat.add_le_add_right (Nat.mul_le_mul_right _ (by omega)) _
    intro i hi
    obtain ⟨j,_,rfl⟩ := List.mem_map.mp hi
    exact j.isLt

variable {K I O : Type} {G : Network K I O}
theorem RawCode.transfer (g : RawCode G a) (s : Lists G a) (l : Labels z d G.Reg)
    (hd : d ≤ z+10) :
    g.traffic s l ≤ g.price s * probeFee z := by
  refine (g.traffic_le s l).trans (Nat.mul_le_mul ?_ ?_)
  · unfold RawCode.price
    rw [g.exact]
    omega
  · unfold probeFee;gcongr

end ThinMatmul.RawPort

namespace ThinMatmul.BudgetTransfer
open RawPort WireNames Transpose GroupedRect.Combine GroupedCopies IntegralList
open Cascade.Compile (Poly)

variable {K : Type} [Lean.Grind.CommRing K] {I x y k r e u v z t a b : ℕ}
local instance : DecidableEq (Target I x y k).X :=
  inferInstanceAs (DecidableEq (GroupedRect.Combine.Block I x y))
variable {F : ListForm K (Target I x y k) r e} {B : Batch F u v}

structure OperandRun (B : Batch F u v) (a b : ℕ) where
  left : RawCode B.first a
  right : RawCode B.right b
  out : RawCode B.decode b
  ls : Lists B.first a
  rs : Lists B.right b
  os : Lists B.decode b

namespace OperandRun
variable (x : OperandRun B a b) (g : NamedRaw z t B)

def tapes := (x.left.tape x.ls g.left, x.right.tape x.rs g.right, x.out.tape x.os g.out)

theorem exact : x.tapes g =
    ((write B.first g.left).map pack, (write B.right g.right).map pack,
      (write B.decode g.out).map pack) := by
  unfold tapes
  erw [x.left.tape_exact x.ls g.left,x.right.tape_exact x.rs g.right,x.out.tape_exact x.os g.out]

def steps := portCost x.left x.right x.out x.ls x.rs x.os

def traffic := x.left.traffic x.ls g.left + x.right.traffic x.rs g.right +
  x.out.traffic x.os g.out

theorem traffic_le (ht : 2304*t ≤ z) (raw : streamSize B ≤ z) :
    x.traffic g ≤ x.steps * probeFee z := by
  unfold streamSize at raw
  unfold steps portCost
  rw [Nat.add_mul,Nat.add_mul]
  exact Nat.add_le_add (Nat.add_le_add (x.left.transfer _ _ (by omega))
    (x.right.transfer _ _ (by omega))) (x.out.transfer _ _ (by omega))

end OperandRun
end ThinMatmul.BudgetTransfer
