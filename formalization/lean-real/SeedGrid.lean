import SeedPayload

/-! The common grid is enumerated with integer inequalities. The
header is determined before any reader is chosen. -/
set_option autoImplicit false
set_option maxHeartbeats 650000
set_option maxRecDepth 5000
namespace ThinMatmul.BudgetTransfer.Flat
open ShortListScale SmoothOrders SingleRun RunLoans IntegerChoice
variable {n d N L C t : ℕ}

def active (t : ℕ) (j : Fin (n+1)) := n ≤ 2*t*j.val ∧ 2*t*j.val+n ≤ 2*t*n
instance (t : ℕ) (j : Fin (n+1)) : Decidable (active t j) := by unfold active; infer_instance

theorem active_iff (ht : 0 < t) (hn : 0 < n) (j : Fin (n+1)) :
    active t j ↔ Grid.Good (1/(t:ℝ)) n j := by
  rw [Grid.Good,Grid.point]
  unfold active
  have eq : n ≤ 2*t*j.val ↔ (n:ℝ) ≤ 2*t*j.val := by exact_mod_cast Iff.rfl
  have eq' : 2*t*j.val+n ≤ 2*t*n ↔ 2*(t:ℝ)*j.val+n ≤ 2*t*n := by exact_mod_cast Iff.rfl
  rw [eq,eq']
  constructor
  · rintro ⟨p,q⟩
    constructor <;> field_simp <;> linarith
  · rintro ⟨p,q⟩
    field_simp at p q
    constructor <;> linarith

def aspectList (n t : ℕ) :=
  (List.finRange (n+1)).filterMap fun j => if h : active t j then some (⟨j,h⟩ : {j // active t j}) else none

theorem aspect_num (n t : ℕ) : (aspectList n t).length ≤ n+1 :=
  (List.length_filterMap_le _ _).trans List.length_finRange.le

theorem aspect_hit (j : Fin (n+1)) (hj : active t j) :
    ⟨j,hj⟩ ∈ aspectList n t :=
  List.mem_filterMap.mpr ⟨j,List.mem_finRange _,dite_eq_left hj⟩

def Prepared (n t L : ℕ) : Prop :=
  ∃ hn : 513 ≤ n, 2*(3*scaleCost L+2+1) ≤ n ∧ 1/(n:ℝ) ≤ 1/(t:ℝ)/2 ∧
    ∀ j : Fin (n+1), active t j → ∀ d, Φ n ≤ d → d ≤ n^5 →
      let h := metadata hn d L j
      h.Exact d L (Grid.point n j) ∧ ∀ p, ∃ w : h.Program p, w.Valid n d (scaleCost L)

theorem prepare (hl : 184921 ≤ L) (ht : 2 ≤ t) :
    ∃ N, ∀ n ≥ N, Prepared n t L := by
  have hp : 0 < t := by omega
  have a : 0 < 1/(t:ℝ) := by positivity
  have b : 1/(t:ℝ) ≤ 1/2 := one_div_le_one_div_of_le (by norm_num) (by exact_mod_cast ht)
  obtain ⟨T,w⟩ := thin_witness (δ:=1/(t:ℝ)/2) (by positivity) (by linarith) hl
  refine ⟨max (max T (2*t)) (max 513 (2*(3*scaleCost L+2+1))),?_⟩
  intro n large
  have hn : 513 ≤ n := by omega
  have np : 0 < n := by omega
  refine ⟨hn,by omega,?_,?_⟩
  · have low : 2*(t:ℝ) ≤ n := by exact_mod_cast (show 2*t ≤ n by omega)
    field_simp
    linarith
  intro j row d hd hu
  have cast := (active_iff hp np j).mp row
  have pr := w n (by omega) j.val n np (Nat.le_of_lt_succ j.isLt) cast.1 cast.2 hn
    0 (by simp)
  have eq : policy j.val n n 0 = Adaptive.zero (binary j.val n n) := by
    simp [policy,Adaptive.zero]
  dsimp only at pr
  rw [eq] at pr
  obtain ⟨paid,est,fin,fit,_⟩ := pr.2 d hd hu
  exact from_script hl hn hd hu j paid est fin fit

end ThinMatmul.BudgetTransfer.Flat
