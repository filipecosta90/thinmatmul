import PrintChain

/-! Divide the actual list of factors, including its equality tests, at the
same boundaries as the length proof. -/
namespace ThinMatmul.IntegralAlgebra.ColumnX
open Initial (radius reserve width)
open SpareCopies
open Population (ell)
open SingleRun.Spare (reserved)
open IntegralLayers (exponent raw)
open Layer (Layout Support)
open WindowPower (budget)
open PackedFourier.X (stripe)
open Initial.Replay
open ChainRows (Ribbon)
set_option maxRecDepth 6000
set_option maxHeartbeats 900000
set_option cleanup.letToHave false
section
attribute [local instance] Lean.Grind.Semiring.natCast
variable {m n D N b k : ℕ} {hm : 0 < m} {B S T : Type}


variable (l r : List (Axis hm))

def splitDec (l r : List (Axis hm)) : Decisions (l++r) → Decisions l × Decisions r := by
  match l with
  | [] => exact fun t => (.nil,t)
  | i::u =>
    intro t
    change Decisions (i::(u++r)) at t
    match t with
    | .cons e b =>
      let v := splitDec u r b
      exact (.cons e v.1,v.2)

def groupParts (hn : 513 ≤ n) (hu : D ≤ n^5) (small : m ≤ 2^SmoothOrders.commonBits n)
    (ls : List (List (Axis hm))) (t : Decisions ls.flatten) (q : Good n ls.flatten)
    (fit : ∀ a ∈ ls, a.length ≤ D*ell n^2) :
    Writes ls.flatten n D (ls.length+1) := by
  match ls with
  | [] => exact leaf [] t hn hu small q (Nat.zero_le _)
  | a::ls =>
    have h : Good n a := fun u e => q _ (List.mem_append_left _ e)
    have j : Good n ls.flatten := fun u e => q _ (List.mem_append_right _ e)
    let v := splitDec a ls.flatten t
    rw [List.flatten_cons,List.length_cons,add_comm (ls.length+1) 1]
    exact Writes.pair _ _ v.1 v.2 (leaf a v.1 hn hu small h (fit _ List.mem_cons_self))
      (groupParts hn hu small ls v.2 j (fun u e => fit _ (List.mem_cons_of_mem _ e))) h j

def runParts (hn : 513 ≤ n) (hu : D ≤ n^5) (small : m ≤ 2^SmoothOrders.commonBits n)
    (pos : 0 < D) (test : Decisions l) (q : Good n l) :
    Σ t : ℕ, {_r : Writes l n D t // t*(D*ell n^2) ≤ l.length + 2*(D*ell n^2)} := by
  have hp := Nat.mul_pos pos (Nat.pow_pos (Population.ell_pos n) (n:=2))
  have h := BlockVariance.parts_flat hp l
  refine ⟨(BlockVariance.parts (D*ell n^2) l).length+1,?_,?_⟩
  · have u := groupParts hn hu small (BlockVariance.parts (D*ell n^2) l)
      (h.symm ▸ test) (h.symm ▸ q) (BlockVariance.parts_short hp l)
    rw [h] at u
    exact u
  · rw [Nat.succ_mul]
    have := BlockVariance.parts_count hp l
    omega

end
end ThinMatmul.IntegralAlgebra.ColumnX
