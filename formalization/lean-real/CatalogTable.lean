import StraightCatalogBase
import CatalogError

/-! A fixed table covers all pairs of integer side lengths in the
specified range. The real-valued labels occur only in proofs. -/
namespace ThinMatmul.BudgetTransfer.Grid
open ShortListScale
variable {n C L u v q : ℕ} {ρ σ A δ : ℝ}

structure Table (δ : ℝ) (n C L : ℕ) where
  pos : 0 < δ
  large : 513 ≤ n
  fine : 1/(n:ℝ) ≤ δ/2
  atPoint : ∀ j : Fin (n+1), Good δ n j → Catalog n C L (point n j)

theorem tables (hd : 0 < δ) (hh : δ ≤ 1/2) (hl : 184921 ≤ L) :
    ∃ C N : ℕ, ∀ n ≥ N, Nonempty (Table δ n C L) := by
  obtain ⟨C,N,h⟩ := supply hd hh hl
  refine ⟨C,N,?_⟩
  intro n hn
  obtain ⟨big,time,fine,source⟩ := h n hn
  refine ⟨hd,big,fine,fun j good => Classical.choice
    ((source j good).catalog big time (by omega) ?_ ?_)⟩
  · linarith [good.1]
  · linarith [good.2]

def shift (r : Realized n q L σ A) (hn : 0 < n)
    (near : |σ-ρ| ≤ 1/n) (hl : 0 ≤ ρ) (hu : ρ ≤ 1) (sl : 0 ≤ σ) (su : σ ≤ 1) :
    Realized n q L ρ (A+2) where
  F := r.F
  valid := rebase hn near hl hu sl su r.valid
  batch a b room :=
    let B := r.batch a b room
    ⟨B.val,by
      obtain ⟨one,two,three,f,g⟩ := B.property
      have ar := area_pos (I:=r.F.I) (x:=r.F.x) (y:=r.F.y)
      have hA : A ≤ A+2 := by linarith
      refine ⟨one,two,three,f.trans ?_,g.trans (mul_le_mul_of_nonneg_left (raise_cost hA _) ar)⟩
      rw [wide_zero,wide_zero]
      exact mul_le_mul_of_nonneg_left (raise_cost hA _) (mul_nonneg (by positivity) ar)⟩

def Table.read (t : Table δ n C L) (u v : ℕ) (hv : 0 < v)
    (lo : δ ≤ (u:ℝ)/v) (hi : (u:ℝ)/v ≤ 1-δ) :
    Catalog n C L (point n (pick n u v)) :=
  t.atPoint _ (pick_good t.pos (by have := t.large;omega) t.fine hv lo hi).1

end ThinMatmul.BudgetTransfer.Grid
