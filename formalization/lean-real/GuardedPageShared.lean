import GuardedPageRun

/-! Materialize each aspect once per scale, then take products of the
three lists. The total number of seed rows is logarithmic in the area. -/
set_option autoImplicit false
set_option maxHeartbeats 400000
set_option maxRecDepth 5000

namespace ThinMatmul.BudgetTransfer.Flat
open ShortListScale
variable {n N : ℕ}

theorem page_budget (hn : 513 ≤ n) (i : PageIndex n N) : 2^(n * depth i) ≤ 8*N := by
  have hn' : 0 < n := by omega
  have hd : 0 < depth i := hn'.trans_le
    ((parameters hn (show Φ n ≤ depth i from (depthIndex i).property)).large.trans (depthIndex i).property)
  have size := depth_size hn' i
  have pos := (Nat.mul_pos hn' hd).trans_le (size.trans (Nat.log2_le_self _))
  rwa [← Cascade.Compile.Guarded.cheap_iff,Cascade.Compile.Guarded.cheap,decide_eq_true_eq,and_iff_right pos]

theorem scale_rows (hn : 0 < n) (N : ℕ) : (n+1)*pageCount n N ≤ 2*(8*N).log2 := by
  have ph : 1 ≤ Φ n := Nat.mul_pos hn (Nat.mul_pos (Nat.two_pow_pos _) (Population.ell_pos _))
  have c : pageCount n N ≤ (8*N).log2 / n := by
    rw [pageCount,Nat.sub_le_iff_le_add]
    exact Nat.add_le_add (min_le_right _ _) ph
  have one : n*pageCount n N ≤ (8*N).log2 := by
    rw [Nat.mul_comm]
    exact (Nat.le_div_iff_mul_le hn).mp c
  calc
    _ ≤ (2*n)*pageCount n N := Nat.mul_le_mul_right _ (by omega)
    _ ≤ 2*(8*N).log2 := by rw [Nat.mul_assoc]; exact Nat.mul_le_mul_left _ one

end ThinMatmul.BudgetTransfer.Flat

namespace ThinMatmul.Cascade.Compile.Guarded
open BudgetTransfer ShortListScale Grid
variable {n n₁ n₂ N C L : ℕ}

structure Shared (n n₁ n₂ N C L : ℕ) where
  top : List (Shelf n N C L)
  mid : List (Shelf n₁ N C L)
  bot : List (Shelf n₂ N C L)

def share (M : Machine) (N : ℕ) : Shared M.n M.mid M.bot N M.J M.L :=
  ⟨M.table.top.map (store N),M.table.mid.map (store N),M.table.bot.map (store N)⟩

def Shared.stacks (p : Shared n n₁ n₂ N C L) :=
  cross p.top (cross p.mid p.bot Prod.mk) Prod.mk

def Shared.run (a b K W R : ℕ) (p : Shared n n₁ n₂ (a*b) C L) :=
  fromPages a b K W R p.stacks

theorem share_eq (M : Machine) (N : ℕ) : (share M N).stacks = retained M N := by
  simp only [Shared.stacks,share,retained,Menu.stations,cross,List.map_flatMap,
    List.flatMap_map,List.map_map,Function.comp_def,cut]

theorem shared_run (M : Machine) (a b K W R : ℕ) :
    (share M (a*b)).run a b K W R = execute M a b K W R := by
  rw [Shared.run,share_eq]
  exact paged_eq M a b K W R

def shelfCount (l : List (Shelf n N C L)) :=
  (l.map fun p => p.val.table.entries.length).sum

def Shared.count (p : Shared n n₁ n₂ N C L) :=
  shelfCount p.top + shelfCount p.mid + shelfCount p.bot

def Short (M : Machine) :=
  M.table.top.length ≤ M.n+1 ∧ M.table.mid.length ≤ M.mid+1 ∧ M.table.bot.length ≤ M.bot+1

theorem machine_short {δ : ℝ} (p : Strip δ n C L) (u : Strip δ n₁ C L)
    (v : Strip δ n₂ C L) (price : ℝ) (ok : price = catalogCost L C) :
    Short (machine p u v price ok) := ⟨p.short,u.short,v.short⟩

theorem shelf_bound (l : List (Shelf n N C L)) (few : l.length ≤ n+1) :
    shelfCount l ≤ 2*(8*N).log2 := by
  by_cases e : l = []
  · simp [shelfCount,e]
  have h : 0 < n := by
    have := (l.head e).property.choose_spec.large
    omega
  refine (sum_bounded l _ (fun p _ => p.val.table.len.le)).trans ?_
  exact (Nat.mul_le_mul_right _ few).trans (Flat.scale_rows h N)

theorem shared_count (M : Machine) (N : ℕ) (h : Short M) :
    (share M N).count ≤ 6*(8*N).log2 := by
  have t := shelf_bound (share M N).top (by simpa only [share,List.length_map] using h.1)
  have u := shelf_bound (share M N).mid (by simpa only [share,List.length_map] using h.2.1)
  have v := shelf_bound (share M N).bot (by simpa only [share,List.length_map] using h.2.2)
  unfold Shared.count
  omega

end ThinMatmul.Cascade.Compile.Guarded
