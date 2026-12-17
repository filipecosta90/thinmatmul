import GradeWrites

/-! The executable partition is the same partition used for the column
circuit. Include the empty final transform and all copies of every part. -/
set_option autoImplicit false
set_option maxHeartbeats 1500000
set_option maxRecDepth 8000
namespace ThinMatmul.IntegralAlgebra.Initial.Replay.GradeMeter
open ColumnX Layer SpareCopies
open Population (ell)
variable {m n d s t : ℕ} {hm : 0 < m}

def program (n d : ℕ) : List (List (ColumnX.Axis hm)) → ℕ → List Form
  | [] => fun b => [formIssue (hm:=hm) [] n d b]
  | l::ls => combine l ls.flatten (fun b => [formIssue l n d b]) (program n d ls)

theorem recast {l : List (ColumnX.Axis hm)} {a : ℕ → List Form} (e : s = t)
    (x : Writes l n d t) (h : Priced x a) :
    Priced (Eq.mpr (congrArg (Writes l n d) e) x) a := by
  subst s
  exact h

theorem all_parts (hn : 513 ≤ n) (hu : d ≤ n^5)
    (small : m ≤ 2^SmoothOrders.commonBits n)
    (ls : List (List (ColumnX.Axis hm))) (z : Decisions ls.flatten)
    (q : Good n ls.flatten) (fit : ∀ a ∈ ls, a.length ≤ d*ell n^2) :
    Priced (groupParts hn hu small ls z q fit) (program n d ls) := by
  induction ls with
  | nil =>
    exact single z hn hu small q (Nat.zero_le _)
  | cons l ls ih =>
    have h : Good n l := fun u e => q _ (List.mem_append_left _ e)
    have j : Good n ls.flatten := fun u e => q _ (List.mem_append_right _ e)
    let v := splitDec l ls.flatten z
    have a : Priced _ _ := single v.1 hn hu small h (fit _ List.mem_cons_self)
    have b : Priced _ _ := ih v.2 j (fun u e => fit _ (List.mem_cons_of_mem _ e))
    have w : Priced _ _ := priced_pair v.1 v.2 h j _ _ a b
    rw [groupParts,program]
    intro B b N e src dst enough k
    exact recast (Nat.add_comm (ls.length+1) 1) _ w e src dst enough k

end ThinMatmul.IntegralAlgebra.Initial.Replay.GradeMeter
