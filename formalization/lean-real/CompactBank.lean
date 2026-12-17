import FiniteBook

/-! An empty vector layer can have unboundedly many unused registers.
Index only the names visible on its inputs. All other names share a
sentinel that reads zero on every basis vector. -/
set_option autoImplicit false
set_option maxHeartbeats 480000
namespace ThinMatmul.BudgetTransfer.Flat
open SmoothOrders IntegralAlgebra IntegralLayers Layer Transpose
variable {m z r b : ℕ}

structure Bank (m z r : ℕ) where
  width : ℕ
  fan : ℕ
  code : Code m width fan
  input : Table z (Fin width)
  port : Fin r → Fin width

namespace Bank
variable (a : Bank m z r)

def index (x : Fin a.width) : Fin (z+1) :=
  ⟨a.input.entries.idxOf x, Nat.lt_succ_of_le
    ((List.idxOf_le_length (a:=x) (l:=a.input.entries)).trans_eq a.input.len)⟩

theorem same (x : Fin a.width) (i : Fin z) :
    a.index x = a.index (a.input.read i) ↔ x = a.input.read i := by
  refine ⟨fun eq => ?_,fun h => congrArg a.index h⟩
  have known : a.input.entries.idxOf (a.input.read i) < a.input.entries.length :=
    List.idxOf_lt_length_of_mem (by unfold Table.read; exact List.getElem_mem _)
  have h : a.input.entries.idxOf x = a.input.entries.idxOf (a.input.read i) := congrArg Fin.val eq
  have hx := h.trans_lt known
  exact (List.getElem_idxOf hx).symm.trans
    ((getElem_congr (rfl : a.input.entries = a.input.entries) h hx).trans (List.getElem_idxOf known))

def trim : Bank m z r :=
  if a.code.isEmpty then ⟨z+1,0,[],tab (a.index ∘ a.input.read),a.index ∘ a.port⟩ else a

def eval (i : Fin z) (j : Fin r) :=
  Layer.run (read (m:=m) a.code) (basis (a.input.read i)) (a.port j)

def work := Sparse.vectorCost (Schedule.fin a.width) a.fan (read (m:=m) a.code).length
def edges (b : ℕ) := ∀ f ∈ read (m:=m) a.code, EdgeBits m b f

theorem sound (h : a.edges b) :
    a.trim.eval = a.eval ∧ a.trim.work = a.work ∧ a.trim.edges b := by
  unfold trim
  split
  · next e =>
    have nil : a.code = [] := List.isEmpty_iff.mp e
    refine ⟨?_,by simp [work,read,nil,Sparse.vectorCost],by simp [edges,read]⟩
    funext i j
    simp [eval,read,Layer.run,Transpose.basis,Transpose.put,nil,same]
  exact ⟨rfl,rfl,h⟩

theorem short : a.trim.width ≤ z + 1 + a.work := by
  unfold trim
  split
  · exact Nat.le_add_right ..
  next e =>
    have pos : 0 < a.code.length := List.length_pos_iff.mpr
      (fun f => e (List.isEmpty_iff.mpr f))
    have big : 0 < 3*(a.fan+1)*(read (m:=m) a.code).length := by
      rw [read,List.length_map]
      positivity
    apply le_trans _ (Nat.le_add_left _ _)
    simpa only [work,Sparse.vectorCost,Schedule.size_fin] using
      Nat.le_mul_of_pos_right a.width big

end Bank
end ThinMatmul.BudgetTransfer.Flat
