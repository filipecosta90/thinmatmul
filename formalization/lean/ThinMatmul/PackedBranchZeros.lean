import ThinMatmul.PackedBranchEdges

/-!
# Vanishing on the forbidden classes

On a first move a lift has only pivot support. On a second move
the ordinary decoder sees equal columns at a pivot and its paired
low coordinate. Their difference cancels in the output basis.
-/
namespace ThinMatmul.PackedBranch.Parallel
open Lean.Grind ThinMatmul.MultiTensor
open ThinMatmul.ReaderSwap
open ThinMatmul.ReaderResidue (pos)
universe u
variable {K : Type u} [CommRing K] {h n L : Nat}

theorem send_ordinary (hn : 0 < n) (hh : 0 < h) (z : Quotients K (n+1))
    (j : Fin (a0 false n)) (b : Nat) :
    send false hh z (ReaderSwap.ordinary hn j).1 (ReaderSwap.ordinary hn j).2 b = 0 := by
  apply Classical.byContradiction
  intro nz
  simp only [send,weave,localLift,row] at nz
  split at nz
  · rcases supported hn _ _ _ nz with ⟨i,e⟩ | ⟨e,_⟩
    · exact ordinary_ne_pivot hn j i e.symm
    · contradiction
  · exact nz rfl

def spike (K : Type u) [CommRing K] (i : Fin n) (r : Fin h) (b : Nat) :
    Exchange K true n := fun t => if i = t.1 ∧ b = pos r t.2.val then 1 else 0

theorem spike_value (K : Type u) [CommRing K] (hn : 0 < n) (i : Fin n)
    (r : Fin h) (b : Fin L) :
    gather true r (unit ((pivot (second:=true) hn i).1,(pivot (second:=true) hn i).2,b)) =
    ReaderSwap.pack (gather true r (unit ((ReaderSwap.low hn i).1,(ReaderSwap.low hn i).2,b)))
      (spike K i r b.val) := by
  funext z k
  have elem (y : Copy true n) :
      gather true r (unit (K:=K) (y.1,y.2,b)) z k =
      if y = z ∧ b.val = pos r k.val then 1 else 0 := by
    simp only [gather,unit,Prod.ext_iff,and_assoc]
  change _ = gather true r _ z k + directions (spike K i r b.val) z k
  rw [elem (pivot hn i),elem (ReaderSwap.low hn i)]
  by_cases fst : ∃ j, pivot (second:=true) hn j = z
  · obtain ⟨j,rfl⟩ := fst
    have e : directions (spike K i r b.val) (pivot hn j) k = spike K i r b.val (j,k) :=
      congrFun (pivots hn _) (j,k)
    have iff : pivot (second:=true) hn i = pivot hn j ↔ i = j :=
      ⟨fun e => pivot_inj hn e,congrArg _⟩
    have ne := Ne.symm (pivot_ne_low hn j i)
    simp [e,iff,ne,spike,AddCommMonoid.zero_add]
  by_cases snd : ∃ j, ReaderSwap.low hn j = z
  · obtain ⟨j,rfl⟩ := snd
    have iff : ReaderSwap.low hn i = ReaderSwap.low hn j ↔ i = j :=
      ⟨fun e => low_inj hn e,congrArg _⟩
    have ne := pivot_ne_low hn i j
    simp only [lows,iff,ne,false_and,ite_false,spike]
    grind
  have e : directions (spike K i r b.val) z k = 0 := by
    apply Classical.byContradiction
    intro nz
    rcases supported hn _ _ _ nz with h | ⟨_,a,d⟩
    · exact fst h
    · apply snd
      refine ⟨⟨z.1.val-1,by omega⟩,Prod.ext (Fin.ext ?_) (Fin.ext ?_)⟩ <;>
        simp [ReaderSwap.low] <;> omega
  have h₁ : pivot (second:=true) hn i ≠ z := fun eq => fst ⟨i,eq⟩
  have h₂ : ReaderSwap.low hn i ≠ z := fun eq => snd ⟨i,eq⟩
  simp [h₁,h₂,e,AddCommMonoid.zero_add]

theorem paired_decode (K : Type u) [CommRing K] (hn : 0 < n) (hh : 0 < h)
    (i : Fin n) (b : Fin L) :
    decode hn hh (s:=true) (unit (K:=K)
      ((pivot (second:=true) hn i).1,(pivot (second:=true) hn i).2,b)) =
    decode hn hh (s:=true) (unit ((ReaderSwap.low hn i).1,(ReaderSwap.low hn i).2,b)) := by
  unfold decode
  apply congrArg (weave hh)
  funext r
  rw [spike_value]
  exact congrArg (fun u : ReaderSwap.OrdOut K true hn => (firstInv hn u).val)
    (Subtype.ext (project_pack hn _ _))

end ThinMatmul.PackedBranch.Parallel
