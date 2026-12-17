import ThinMatmul.WindowCacheCost
import ThinMatmul.WindowShearParallel

/-!
# Prefix scans on the original alphabet

The input ports of a sparse prefix can be a proper subset of its
register bank. Only those ports should enter the tensor power in the
scan bound. Empty registers are zero, with no gate for initialization.
-/
namespace ThinMatmul.WindowPower.Unpadded
open Lean.Grind Transpose Dense Layer SpareCopies
universe u
variable {S J : Type} {K : Type u} [CommRing K] {P : Nat}

structure Layout (J S : Type) where
  orig : Schedule J
  slots : Schedule S
  unique : orig.entries.Nodup
  distinct : slots.entries.Nodup
  place : J → S
  atSlot : S → Option J
  exact_slot : ∀ s i, atSlot s = some i ↔ place i = s

variable (a : Layout J S) (fs : List (Step K S P))

def extend (x : J → K) (s : S) : K :=
  match a.atSlot s with
  | none => 0
  | some i => x i

def padded : (t : Nat) → (List J → K) → Tuple S t → K
  | 0, X, _ => X []
  | t+1, X, z => extend a (fun i => padded t (fun w => X (i::w)) z.2) z.1

theorem zero (t : Nat) :
    power (run fs) t (fun _ => 0) = fun _ => 0 := by
  induction t with
  | zero => rfl
  | succ t ih =>
    funext z
    simp only [power,kron,ih,WindowShear.run_zero]

variable [DecidableEq J] [DecidableEq S]

def prefixNet : Network K J S where
  Reg := Reg S S
  eqReg := inferInstance
  regs := Dense.regs a.slots a.slots
  distinct := Dense.distinct _ _ a.distinct a.distinct
  inputs := a.orig
  outputs := a.slots
  inDistinct := a.unique
  outDistinct := a.distinct
  input := fun j => src (a.place j)
  output := Sparse.bank (Sparse.lastBank false fs.length)
  gates := Sparse.code a.slots false fs

theorem prefix_eval (x : J → K) :
    (prefixNet a fs).eval x = run fs (extend a x) := by
  refine (Sparse.program a.slots false fs (scatter (fun j => src (a.place j)) x
    a.orig.entries)).trans (congrArg (run fs) ?_)
  funext s
  let regs := Dense.regs a.slots a.slots
  have nd := Dense.distinct _ _ a.distinct a.distinct
  rw [← pairing_basis regs nd (Sparse.bank false s) (scatter (fun j => src (a.place j)) x a.orig.entries), pairing_swap,
    scatter_pairing _ nd, pairing_swap]
  unfold extend
  split
  · rename_i h
    have eq : (fun i => (basis (Sparse.bank false s : Reg S S) (src (a.place i)) : K)) =
        fun _ => 0 := by
      funext i
      have ne : a.place i ≠ s := fun he => by rw [(a.exact_slot s i).mpr he] at h; contradiction
      simp [basis,put,Sparse.bank,src,ne]
    rw [eq]
    unfold pairing
    induction a.orig.entries with
    | nil => rfl
    | cons i l ih => rw [List.map_cons,List.sum_cons,Semiring.zero_mul,AddCommMonoid.zero_add,ih]
  · rename_i j h
    have eq : (fun i => (basis (Sparse.bank false s : Reg S S) (src (a.place i)) : K)) =
        basis j := by
      funext i
      have he : a.place i = s ↔ i = j := by rw [← a.exact_slot,h]; simp [eq_comm]
      simp [basis,put,Sparse.bank,src,he]
    rw [eq,pairing_basis _ a.unique]

open ScanCircuit in
theorem tensor_prefix (t : Nat) (X : List J → K) (z : Tuple S t) :
    tensor a.orig.entries (matrix (prefixNet a fs)) (entries t z) X =
      power (run fs) t (padded a t X) z := by
  induction t generalizing X with
  | zero => rfl
  | succ t ih =>
    rw [entries,ScanCircuit.tensor,show a.orig.entries = (prefixNet a fs).inputs.entries from rfl,
      ← matrix_apply,prefix_eval,power]
    unfold kron
    refine congrArg (fun v => run fs v z.1) ?_
    funext s
    simp only [padded,extend]
    cases h : a.atSlot s with
    | none => exact (congrFun (zero fs t) z.2).symm
    | some i => exact ih _ z.2

end ThinMatmul.WindowPower.Unpadded
