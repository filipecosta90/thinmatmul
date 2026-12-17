import ThinMatmul.PackedBranchSource

/-!
# Returning the digit product and sorting the children

The two readers pick the same enumeration of residual coordinates
and returned digits. The prototype determines the target shape.
All three legs undo the same ordering when their ranks agree.
-/
namespace ThinMatmul.PackedBranch
open Lean.Grind ThinMatmul.Panel ThinMatmul.Interpolate ThinMatmul.BatchRestriction
open ThinMatmul.MultiTensor ThinMatmul.BatchCanonical
open ThinMatmul.PackedDigit (cross cross_length cross_nodup)
universe u
variable {K : Type u} [CommRing K] {I D Q s p a b c : Nat} {v w : Labels s}

def positions (Q p : Nat) (v : Labels s) :=
  cross (List.finRange Q) (dots (Nat.succ_pos (p+1)) s v)

theorem positions_size (Q p : Nat) (v : Labels s) :
    (positions Q p v).length = Q * (p+2)^((List.ofFn v).count 0) := by
  rw [positions,cross_length,List.length_finRange,dots_length]

theorem positions_nd (Q p : Nat) (v : Labels s) : (positions Q p v).Nodup :=
  cross_nodup (List.nodup_finRange _) (dots_nodup ..)

def sorted (K : Type u) [CommRing K] (I D a b c : Nat) (w : Labels s) :=
  state K I D s (fun _ => a+1) (sourceLength a b c ∘ w)
    (targetLength a b c ∘ w) (fun i => decide (w i = 3))

variable (π : Fin s → Fin s) (fit : D ≤ (positions Q p v).length)

def unpackX (a : Nat) (x : Held I s) : oldHeld s a I :=
  (fun i => if h : x.2 (π i) < a+1 then ⟨x.2 (π i),h⟩ else 0,x.1)

def unpackY (y : BatchCanonical.Reader I D s) : Reader s p × Fin I × Fin Q :=
  let t := Panel.pick (positions Q p v) fit y.2.1
  ((t.2,y.2.2 ∘ π),y.1,t.1)

theorem index_iff (i j : Fin D) :
    Panel.pick (positions Q p v) fit i = Panel.pick (positions Q p v) fit j ↔ i = j := by
  unfold Panel.pick
  rw [(positions_nd ..).getElem_inj,Fin.ext_iff]

theorem unpackY_mem (eq : v = w ∘ π) (f : Fin 4 → Nat)
    (y : BatchCanonical.Reader I D s) (hy : y.2.2 ∈ axes s (f ∘ w)) :
    unpackY π fit y ∈ cross (readers p v f) (cross (List.finRange I) (List.finRange Q)) := by
  have pick : Panel.pick (positions Q p v) fit y.2.1 ∈ positions Q p v := List.getElem_mem _
  refine mem_pair (mem_pair (member pick).2 ((axes_mem ..).mpr ?_))
    (mem_pair (List.mem_finRange _) (member pick).1)
  intro i
  rw [eq]
  exact (axes_mem _ _).mp hy (π i)

theorem sorted_convolution (perm : Reorders π) (eq : v = w ∘ π)
    (x : Held I s) (y z : Fin s → Nat) (hx : x.2 ∈ axes s (fun _ => a+1)) :
    convolutionBlocks (K:=K) v (unpackX π a x).1 (y ∘ π) (z ∘ π) =
    convolution (fun i => decide (w i = 3)) x.2 y z := by
  let f := fun i => if (if decide (w i = 3) then x.2 i + z i = y i
      else x.2 i + y i = z i) then (1:K) else 0
  refine Eq.trans ?_ (prod_reorder π perm f)
  apply congrArg prod
  funext i
  have h := (axes_mem ..).mp hx (π i)
  by_cases e : w (π i) = 3 <;> simp [unpackX,h,eq,e,f,eq_comm,Nat.add_comm]

theorem sorted_coeff (perm : Reorders π) (eq : v = w ∘ π)
    (x : Held I s) (y z : BatchCanonical.Reader I D s)
    (hx : x.2 ∈ axes s (fun _ => a+1)) :
    ((branch K p a b c v).prod (reserve K I Q)).coeff
      (unpackX π a x) (unpackY π fit y) (unpackY π fit z) =
    (sorted K I D a b c w).coeff x y z := by
  have same := sorted_convolution (K:=K) π perm eq x y.2.2 z.2.2 hx
  simp only [Tensor.prod,branch,reserve,unpackY,same,sorted,state,
    show (unpackX π a x).2 = x.1 from rfl]
  have h := index_iff fit y.2.1 z.2.1
  rw [Prod.ext_iff] at h
  split <;> split <;> split <;> grind

noncomputable section
open scoped Classical

def give (K : Type u) [CommRing K] (I a b c : Nat) (π : Fin s → Fin s)
    (perm : Reorders π) (eq : v = w ∘ π) (fit : D ≤ (positions Q p v).length) :
    Restriction ((branch K p a b c v).prod (reserve K I Q)) (sorted K I D a b c w) := by
  refine ⟨_,route_valid (A:=(branch K p a b c v).prod (reserve K I Q))
    (B:=sorted K I D a b c w) ((branch_distinct ..).prod (reserve_nd I Q))
    (unpackX π a) (unpackY π fit) (unpackY π fit) ?_ ?_ ?_ ?_⟩
  · exact fun _ _ => mem_pair (indices_cover ..) (List.mem_finRange _)
  · exact fun y h => unpackY_mem π fit eq _ y (member (member h).2).2
  · exact fun z h => unpackY_mem π fit eq _ z (member (member h).2).2
  · exact fun x hx y _ z _ => sorted_coeff π fit perm eq x y z (member hx).2

end
end ThinMatmul.PackedBranch
