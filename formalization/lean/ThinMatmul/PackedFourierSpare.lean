import ThinMatmul.PackedFourierTarget
import ThinMatmul.SingleRunSpare

/-! Reserve an exterior diagonal factor through the whole packed
program. The terminal crop selects a prefix of the product of the
reserved and active copies. -/
namespace ThinMatmul.PackedFourier
open Lean.Grind MultiTensor
open OuterBlocks (simultaneous)
open GroupedRect.Combine (blocks blocks_nd)
open PackedDigit (cross cross_nodup)
open MultiTerminal (width_pos reverse_pick split_iff)
open Copies (combine major minor)
universe u
variable {K : Type u} [CommRing K] {I J H x y k a b : Nat}

def apart (le : I ≤ H*J) (i : GroupedRect.Combine.Block I a b) :
    Fin H × GroupedRect.Combine.Block J a b :=
  let z := Fin.castLE le i.1
  (major (width_pos z) z,minor (width_pos z) z,i.2)

theorem apart_mem (le : I ≤ H*J) (i : GroupedRect.Combine.Block I a b) :
    apart le i ∈ cross (List.finRange H) (blocks J a b).entries :=
  mem_pair (List.mem_finRange _) ((blocks J a b).covers _)

def reservedTensor (K : Type u) [CommRing K] (H J x y k : Nat) :=
  (diag K (List.finRange H)).prod (simultaneous K J x y k)

theorem reserved_nd (K : Type u) [CommRing K] (H J x y k : Nat) :
    (reservedTensor K H J x y k).Distinct :=
  Tensor.Distinct.prod
    ⟨List.nodup_finRange _,List.nodup_finRange _,List.nodup_finRange _⟩
    ⟨blocks_nd,blocks_nd,blocks_nd⟩

theorem spare_coeff (le : I ≤ H*J) (i : GroupedRect.Combine.Block I x y)
    (j : GroupedRect.Combine.Block I y k) (o : GroupedRect.Combine.Block I x k) :
    (reservedTensor K H J x y k).coeff (apart le i) (apart le j) (apart le o) =
      (simultaneous K I x y k).coeff i j o := by
  have hij := (PackedBranch.cast_eq le i.1 j.1).symm.trans (split_iff _ _)
  have hio := (PackedBranch.cast_eq le i.1 o.1).symm.trans (split_iff _ _)
  simp only [reservedTensor,simultaneous,OuterBlocks.matrix,Tensor.prod,diag,delta,apart,hij,hio]
  grind

def restoreCopies (x y k : Nat) (le : I ≤ H*J) :
    Restriction (reservedTensor K H J x y k) (simultaneous K I x y k) := by
  let A := reservedTensor K H J x y k
  let B := simultaneous K I x y k
  letI : DecidableEq A.X := (inferInstance : DecidableEq (Fin H × GroupedRect.Combine.Block J x y))
  letI : DecidableEq A.Y := (inferInstance : DecidableEq (Fin H × GroupedRect.Combine.Block J y k))
  letI : DecidableEq A.Z := (inferInstance : DecidableEq (Fin H × GroupedRect.Combine.Block J x k))
  exact ⟨route A B (apart le) (apart le) (apart le),
    route_valid (A:=A) (B:=B) (reserved_nd ..) (apart le) (apart le) (apart le)
      (fun i _ => apart_mem _ i) (fun j _ => apart_mem _ j) (fun o _ => apart_mem _ o)
      (fun i _ j _ o _ => spare_coeff le i j o)⟩

def restoreRank (H : Nat) (R : Rank (simultaneous K J x y k)) (le : I ≤ H*J) :
    Rank (simultaneous K I x y k) :=
  ((Rank.direct (List.finRange H) (List.nodup_finRange _)).prod R).restrict
    (restoreCopies x y k le)

theorem restore_terms (H : Nat) (R : Rank (simultaneous K J x y k)) (le : I ≤ H*J) :
    (restoreRank H R le).terms = H * R.terms :=
  (Rank.terms_prod (Rank.direct (List.finRange H) (List.nodup_finRange _)) R).trans
    (congrArg (· * R.terms) List.length_finRange)

variable (R : Rank (simultaneous K J x y k)) (le : I ≤ H*J)

def repeated (u : Fin H) (w : Fin R.terms) : Fin (restoreRank H R le).terms :=
  Fin.cast (restore_terms H R le).symm (combine u w)

theorem repeated_get (u : Fin H) (w : Fin R.terms) :
    (restoreRank H R le).wires.get (repeated R le u w) = (u,R.wires.get w) := by
  have hu : u.val < (List.finRange H).length := by simp
  have hw : w.val < R.wires.length := w.isLt
  have h : u.val*R.wires.length+w.val < (cross (List.finRange H) R.wires).length :=
    (repeated R le u w).isLt
  exact (MultiTerminal.cross_get _ _ hu hw h).trans (by rw [List.getElem_finRange];rfl)

theorem repeated_all (j : Fin (restoreRank H R le).terms) :
    ∃ u w, j = repeated R le u w := by
  let z := Fin.cast (restore_terms H R le) j
  refine ⟨major (width_pos z) z,minor (width_pos z) z,?_⟩
  simp only [repeated,Copies.join_split,z,Fin.cast_cast,Fin.cast_refl,id_eq]

theorem restore_left (i : GroupedRect.Combine.Block I x y) (u : Fin H) (w : Fin R.terms) :
    (restoreRank H R le).formula.maps.left i ((restoreRank H R le).wires.get (repeated R le u w)) =
      delta (apart le i).1 u * R.formula.maps.left (apart le i).2 (R.wires.get w) := by
  rw [repeated_get]
  let A := Rank.direct (K:=K) (List.finRange H) (List.nodup_finRange _)
  let f : (Fin H × GroupedRect.Combine.Block J x y) → K :=
    fun j => (A.prod R).formula.maps.left j (u,R.wires.get w)
  refine Eq.trans (pick (I:=Fin H × GroupedRect.Combine.Block J x y) _
    ((reserved_nd K H J x y k).1) (apart le i) (apart_mem _ _) f) ?_
  letI := A.eq
  letI := R.eq
  exact reverse_pick _ (cross_nodup A.distinct R.distinct) (u,R.wires.get w)
    (mem_pair (List.mem_finRange _) (List.get_mem _ _))
    (fun t => delta (apart le i).1 t.1 * R.formula.maps.left (apart le i).2 t.2)

theorem restore_right (i : GroupedRect.Combine.Block I y k) (u : Fin H) (w : Fin R.terms) :
    (restoreRank H R le).formula.maps.right i ((restoreRank H R le).wires.get (repeated R le u w)) =
      delta (apart le i).1 u * R.formula.maps.right (apart le i).2 (R.wires.get w) := by
  rw [repeated_get]
  let A := Rank.direct (K:=K) (List.finRange H) (List.nodup_finRange _)
  let f : (Fin H × GroupedRect.Combine.Block J y k) → K :=
    fun j => (A.prod R).formula.maps.right j (u,R.wires.get w)
  refine Eq.trans (pick (I:=Fin H × GroupedRect.Combine.Block J y k) _
    ((reserved_nd K H J x y k).2.1) (apart le i) (apart_mem _ _) f) ?_
  letI := A.eq
  letI := R.eq
  exact reverse_pick _ (cross_nodup A.distinct R.distinct) (u,R.wires.get w)
    (mem_pair (List.mem_finRange _) (List.get_mem _ _))
    (fun t => delta (apart le i).1 t.1 * R.formula.maps.right (apart le i).2 t.2)

theorem restore_out (i : GroupedRect.Combine.Block I x k) (u : Fin H) (w : Fin R.terms) :
    (restoreRank H R le).formula.maps.out i ((restoreRank H R le).wires.get (repeated R le u w)) =
      delta (apart le i).1 u * R.formula.maps.out (apart le i).2 (R.wires.get w) := by
  rw [repeated_get]
  let A := Rank.direct (K:=K) (List.finRange H) (List.nodup_finRange _)
  let f : (Fin H × GroupedRect.Combine.Block J x k) → K :=
    fun j => (A.prod R).formula.maps.out j (u,R.wires.get w)
  refine Eq.trans (pick (I:=Fin H × GroupedRect.Combine.Block J x k) _
    ((reserved_nd K H J x y k).2.2) (apart le i) (apart_mem _ _) f) ?_
  letI := A.eq
  letI := R.eq
  exact reverse_pick _ (cross_nodup A.distinct R.distinct) (u,R.wires.get w)
    (mem_pair (List.mem_finRange _) (List.get_mem _ _))
    (fun t => delta (apart le i).1 t.1 * R.formula.maps.out (apart le i).2 t.2)

end ThinMatmul.PackedFourier
