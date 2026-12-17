import PlainPacketComputed
import AddressFirst
import StraightPowered
import ThinMatmul.PathBatch
import ThinMatmul.SparsePorts

/-! Count instructions before projection. A sparse update always
reads its main edge, even on rows with no extra predecessors. -/
set_option autoImplicit false
set_option maxHeartbeats 400000
namespace ThinMatmul.SourceDebit
open Transpose GroupedRect Layer
universe w
variable {K : Type w} {I O J T S : Type} {P r t : Nat}

def compact (N : Network K I O) := N.gates.length ≤ 2*(N.gates.map Gate.cost).sum

theorem compact.bound {N : Network K I O} (h : compact N) :
    N.inputs.size + N.gates.length ≤ 2*N.cost := by
  unfold compact at h
  unfold Network.cost
  omega

theorem ports {N : Network K I O} (h : compact N) (s : Schedule J)
    (nd : s.entries.Nodup) (f : J → O) : compact (Bank.ports N s nd f) := h

theorem link {A : Network K I J} {B : Network K J T}
    (h : compact A) (e : compact B) : compact (Link.link A B) := by
  unfold compact at *
  simp only [Link.link,List.length_append,List.length_map,List.map_append,List.sum_append,
    Link.move_cost,Link.bridge_cost]
  omega

theorem graft {A : Network K I O} {B : Network K J T}
    (h : compact A) (e : compact B) (f : J → O) : compact (Bank.graft A B f) :=
  link (ports h B.inputs B.inDistinct f) e

theorem transposed {N : Network K I O} (h : compact N) : compact N.transpose := by
  have e : Gate.cost ∘ (@Gate.transpose K N.Reg) = Gate.cost := funext Gate.cost_transpose
  simp only [compact,Network.transpose,List.length_map,List.length_reverse,List.map_map,
    e,List.map_reverse,List.sum_reverse]
  exact h

theorem copies [DecidableEq J] (s : Schedule J) (nd : s.entries.Nodup) {N : Network K I O}
    (h : compact N) : compact (repeatNetwork s nd N) := by
  simp only [compact,repeatNetwork,gate_cost]
  simp only [repeatGates,List.length_flatMap,List.map_const',
    List.length_map,List.sum_replicate_nat]
  exact Nat.le_trans (Nat.mul_le_mul_left _ h) (Nat.le_of_eq (by ac_rfl))

theorem sparse (s : Schedule S) (b : Bool) (fs : List (Step K S P)) :
    (Sparse.code s b fs).length ≤ 2*((Sparse.code s b fs).map Gate.cost).sum := by
  induction fs generalizing b with
  | nil => exact Nat.le_refl 0
  | cons f fs ih =>
    have rows (l : List S) : (Sparse.layer b f l).length ≤
        2*((Sparse.layer b f l).map Gate.cost).sum := by
      induction l with
      | nil => exact Nat.le_refl 0
      | cons i l step =>
        have sz (u : List (S × K)) : (Sparse.terms b i u).length = 4*u.length := by
          simp [Sparse.terms,List.length_flatMap,Nat.mul_comm,List.map_const',List.sum_replicate_nat]
        rw [show Sparse.layer b f (i::l) =
          Sparse.write b f i ++ Sparse.layer b f l from rfl]
        simp only [Sparse.write,List.length_append,List.length_cons,List.map_append,
          List.sum_append,List.map_cons,List.sum_cons,sz,Sparse.term_cost,Gate.cost]
        omega
    rw [Sparse.code,List.length_append,List.map_append,List.sum_append,Nat.mul_add]
    exact Nat.add_le_add (rows _) (ih _)

theorem prefix_compact [DecidableEq S] (a : WindowPower.Unpadded.Layout J S) (fs : List (Step K S P)) :
    compact (WindowPower.Unpadded.prefixNet a fs) := sparse a.slots false fs

theorem vector [DecidableEq S] (a : Schedule I) (nd : a.entries.Nodup)
    (s : Schedule S) (hs : s.entries.Nodup) (fs : List (Step K S P)) (f : I → S) (g : Fin r → S) :
    compact (Sparse.vector a nd s hs fs f g) := sparse s false fs

theorem right {N : Network K I (Fin r)} (h : compact N) (p : Fin t → Fin r)
    (c : Fin t → K) : compact (PathBatch.right N p c) := by
  apply link (ports h _ _ _)
  simp [compact,PathBatch.diagonal,Function.comp_def,Gate.cost,List.map_const',List.sum_replicate_nat]
  omega

theorem decode {N : Network K (Fin r) I} (h : compact N) (p : Fin t → Fin r) :
    compact (PathBatch.decode N p) :=
  transposed (ports (transposed h) _ _ _)

end ThinMatmul.SourceDebit
