import ChainGroups
import ChainBillBatches
import VectorBranchNode

/-! The actual jobs fit the row width of each vector branch. -/
namespace ThinMatmul.ChainRows
open PackedBranch (Job Group Shapes)
open PackedFourier (Ticket Chain loan)
variable {n s t : ℕ} {bs : List (List Job)} {ts : List Ticket} {F G : Shapes s} {U W : Shapes t}
  {g : Group t (n^50) bs (loan t n) U W} {p : Chain s n ts F G}

theorem Occurs.mem (seen : Occurs g p) : Ticket.mk t bs ∈ ts := by
  induction seen with
  | head => exact List.mem_cons_self
  | next _ _ _ _ _ ih => exact List.mem_cons_of_mem _ ih

def stageLimit (n M : ℕ) : Limit := ⟨n^M,M*Population.r n,n^M⟩

end ThinMatmul.ChainRows

namespace ThinMatmul.BudgetTransfer.Packed
open ChainRows IntegralAlgebra
open VectorBranch.Oriented (FitsJob)
open PackedBranch (Job Group Shapes batches)
open PackedFourier (Ticket loan)
open SingleRun (Three)
variable {μ : ℕ} {plain : Bool}
variable {n d M L t : ℕ} {a : Three n d μ}
  {bs : List (List Job)} {U W : Shapes t} {g : Group t (n^50) bs (loan t n) U W}
  (b : Packed L a plain)

include b in
theorem width (hM : 1001 ≤ M) : BodyColumns.width d ≤ 2^(M*d) := by
  have hn := b.path.built.hn
  have hd := b.path.built.hd
  have ge := Population.mesh_size (show 257 ≤ n by omega)
  have dn : n ≤ d := (Nat.le_mul_of_pos_right _ ge.1).trans
    ((Nat.le_mul_of_pos_right _ (Population.ell_pos _)).trans hd)
  apply Nat.pow_le_pow_right (by decide)
  have := Nat.mul_le_mul_right d hM
  omega

theorem fits (hM : 1001 ≤ M) (seen : Occurs g b.path.built.path) :
    ∀ l ∈ bs, ∀ j ∈ l, FitsJob (2^(M*d)) (n^29) j := by
  have hn := b.path.built.hn
  have hd := b.path.built.hd
  have ge := Population.mesh_size (show 257 ≤ n by omega)
  have dn : n ≤ d := (Nat.le_mul_of_pos_right _ ge.1).trans
    ((Nat.le_mul_of_pos_right _ (Population.ell_pos _)).trans hd)
  intro l hl j hj
  obtain ⟨⟨x,y⟩,_⟩ := b.path.sizes _ seen.mem l hl j hj
  constructor
  · refine (Nat.mul_le_mul x y).trans ?_
    rw [← pow_succ',← pow_add]
    exact Nat.pow_le_pow_right (by decide) (by have := Nat.mul_le_mul_right d hM; omega)
  · refine (Nat.mul_le_mul_left 2 x).trans ?_
    rw [← pow_succ',← pow_succ']
    have := Nat.pow_le_pow_right (by omega : 0 < n) (by decide : 2 ≤ 29)
    exact Nat.pow_le_pow_right (by decide) (by nlinarith)

theorem residue_fits (seen : Occurs g b.path.built.path) :
    ∀ l ∈ bs, ∀ j ∈ l, (j.p+3)*(j.p+1) ≤ Initial.width n - 1 ∧
      2*(j.p+1) ≤ 2^(n^29) := by
  intro l hl j hj
  have hn := b.path.built.hn
  have size := (b.path.sizes _ seen.mem l hl j hj).2
  have left : (j.p+3)*(j.p+1) ≤ n^4 :=
    (Nat.mul_le_mul size (show j.p+1 ≤ n^2 by omega)).trans_eq (by ring)
  have right : n^4*2 ≤ Initial.width n := Nat.mul_le_mul_left _ (Nat.le_add_left _ _)
  refine ⟨?_,(b.fits (M:=1001) le_rfl seen l hl j hj).2⟩
  have := Nat.pow_pos (show 0 < n by omega) (n:=4)
  omega

include b in
theorem steps (hM : 1001 ≤ M) {l : List PackedHistory.Batch} (hl : l ∈ a.lists) :
    1 + (l.map PackedHistory.Batch.s).sum ≤ (stageLimit n M).steps :=
  (b.batch_sum hl).trans (Nat.pow_le_pow_right (by have := b.path.built.hn; omega) (by omega))

end ThinMatmul.BudgetTransfer.Packed
