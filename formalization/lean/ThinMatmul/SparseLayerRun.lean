import ThinMatmul.SparseLayerNetwork
import ThinMatmul.WindowStorageSlots

/-!
# The register circuit computes the exact prefix values

Scans take words, whereas the sparse expansion addresses tuples.
The conversion extends the input by zero off words of length t.
-/
namespace ThinMatmul.Layer.Sparse
open Lean.Grind Transpose Dense
universe u
variable {K : Type u} [CommRing K] {S : Type} [DecidableEq S] {P : Nat}

theorem layer_output (b : Bool) (f : Step K S P) (rows : List S)
    (v : Reg S S → K) (i : S) :
    execute v (layer b f rows) (bank (!b) i) =
      if i ∈ rows then (f i).eval (fun k => v (bank b k)) else v (bank (!b) i) := by
  induction rows generalizing v with
  | nil => simp [layer,execute]
  | cons j rows ih =>
    have read := write_input b f j v
    have writeEq := write_output b f j v i
    unfold execute layer at *
    rw [List.flatMap_cons,List.foldl_append,ih,read,writeEq]
    by_cases r : i ∈ rows <;> by_cases t : i = j <;> simp [List.mem_cons,t,r] at *

theorem program (s : Schedule S) (b : Bool) (fs : List (Step K S P)) (v : Reg S S → K) :
    (fun i => execute v (code s b fs) (bank (lastBank b fs.length) i)) =
      run fs (fun i => v (bank b i)) := by
  induction fs generalizing v b with
  | nil => rfl
  | cons f fs ih =>
    have eq : (fun i => execute v (layer b f s.entries) (bank (!b) i)) =
        applyStep f (fun i => v (bank b i)) :=
      funext fun i => (layer_output b f s.entries v i).trans (ite_eq_left (s.covers i))
    simp only [code,List.length_cons,lastBank,execute,List.foldl_append]
    exact (ih (!b) _).trans (congrArg (run fs) eq)

theorem correct (s : Schedule S) (nd : s.entries.Nodup) (fs : List (Step K S P)) :
    (network s nd fs).eval = run fs := by
  funext x
  refine (program s false fs (scatter src x s.entries)).trans (congrArg (run fs) ?_)
  funext i
  rw [initial s s nd nd]
  have h : (fun j => basis (bank false i : Reg S S) (src j)) = (basis i : S → K) := by
    funext j; simp [basis,bank,src,put]
  rw [h,pairing_basis _ nd]

end ThinMatmul.Layer.Sparse

namespace ThinMatmul.WindowPower
open Lean.Grind SpareCopies ScanCircuit Transpose
universe u
variable {S : Type} {K : Type u} [CommRing K] {P : Nat}

def byWord (t : Nat) (x : Vec K (Tuple S t)) (w : List S) :=
  if h : w.length = t then x (packTuple t w h) else 0

theorem byWord_read (t : Nat) (x : Vec K (Tuple S t)) (z : Tuple S t) :
    byWord t x (entries t z) = x z := by
  have eq : (entries t z).length = t := by
    clear x
    induction t with
    | zero => rfl
    | succ t ih => rw [entries,List.length_cons,ih]
  rw [byWord,dite_eq_left eq,entries_inj t _ z (pack_entries _ _ eq)]

variable [DecidableEq S] (C : Network K S S)

theorem tensor_read (t : Nat) (x : Vec K (Tuple S t)) (w : List S → K)
    (h : ∀ z, w (entries t z) = x z) (z : Tuple S t) :
    tensor C.inputs.entries (matrix C) (entries t z) w = power C.eval t x z := by
  induction t generalizing w with
  | zero => exact h z
  | succ t ih =>
    rw [entries,ScanCircuit.tensor,← matrix_apply,power]
    unfold kron
    refine congrArg (fun v => C.eval v z.1) ?_
    funext j
    exact ih (fun s => x (j,s)) (fun r => w (j::r)) (fun s => h (j,s)) z.2

theorem prefix_scan (s : Schedule S) (nd : s.entries.Nodup) (fs : List (Layer.Step K S P))
    (t : Nat) (x : Vec K (Tuple S t)) (z : Tuple S t) :
    tensor s.entries (matrix (Layer.Sparse.network s nd fs)) (entries t z) (byWord t x) =
      power (Layer.run fs) t x z := by
  have h := tensor_read (Layer.Sparse.network s nd fs) t x _ (byWord_read t x) z
  rw [Layer.Sparse.correct] at h
  exact h

end ThinMatmul.WindowPower
