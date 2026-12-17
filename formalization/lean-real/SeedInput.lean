import SeedGrid
import SeedOrders

/-! Runtime requirements for one rectangular scale. A payload consists
only of the three cleared programs per retained prime and their ports.
The policy, lengths, dimensions and order choices are computed here. -/
set_option autoImplicit false
set_option maxHeartbeats 500000
set_option maxRecDepth 5000
namespace ThinMatmul.BudgetTransfer.Flat
open ShortListScale SmoothOrders SingleRun RunLoans IntegerChoice
open Cascade.Compile.Guarded (Shelf)
variable {n d N L t : ℕ}

abbrev Aspect (n t : ℕ) := {j : Fin (n+1) // active t j}
theorem Prepared.large (h : Prepared n t L) : 513 ≤ n := h.choose

structure Input (n t L N : ℕ) where
  ready : Prepared n t L
  large : 184921 ≤ L
  get : ∀ (j : Aspect n t) (i : PageIndex n N) (p : choices n),
    let h := metadata ready.large (depth i) L j.val
    {w : h.Program p // w.Valid n (depth i) (scaleCost L)}

namespace Input

theorem available (hl : 184921 ≤ L) (h : Prepared n t L) (N : ℕ) : Nonempty (Input n t L N) := by
  refine ⟨⟨h,hl,?_⟩⟩
  intro j i p
  have e := h.choose_spec.2.2 j.val j.property _ (depthIndex i).property
    (Nat.le_of_lt_succ (depthIndex i).val.isLt)
  exact ⟨(e.2 p).choose,(e.2 p).choose_spec⟩

variable (g : Input n t L N)

def materialize (j : Aspect n t) (i : PageIndex n N) :=
  let h := metadata g.ready.large (depth i) L j.val
  h.fill fun p => (g.get j i p).val

theorem valid (j : Aspect n t) (i : PageIndex n N) :
    (g.materialize j i).Valid (depth i) (scaleCost L) L (Grid.point n j.val) :=
  Header.filled _ (g.ready.choose_spec.2.2 j.val j.property _ (depthIndex i).property
    (Nat.le_of_lt_succ (depthIndex i).val.isLt)).1 _ (fun p => (g.get j i p).property)

def table (j : Aspect n t) : Pages n N := ⟨tab (g.materialize j)⟩

theorem label (j : Aspect n t) :
    (g.table j).Valid (scaleCost L) L (Grid.point n j.val) := by
  have np : 0 < n := Nat.lt_of_lt_of_le (by decide) g.ready.large
  have le : (j.val.val:ℝ) ≤ n := by exact_mod_cast Nat.le_of_lt_succ j.val.isLt
  refine ⟨g.ready.large,g.ready.choose_spec.1,le_trans (by decide) g.large,
    by unfold Grid.point;positivity,(div_le_one (by positivity : 0 < (n:ℝ))).mpr le,?_⟩
  simp only [table,read_tab]
  exact g.valid j

def shelf (j : Aspect n t) : Shelf n N (scaleCost L) L :=
  ⟨g.table j,Grid.point n j.val,g.label j⟩

def strips := (aspectList n t).map g.shelf

theorem short : g.strips.length ≤ n+1 := by
  rw [strips,List.length_map]
  exact aspect_num n t

theorem close (ht : 2 ≤ t) {ρ : ℝ} (lo : 1/(t:ℝ) ≤ ρ) (hi : ρ ≤ 1-1/(t:ℝ)) :
    ∃ j : Aspect n t, g.shelf j ∈ g.strips ∧ |Grid.point n j.val-ρ| ≤ 1/n := by
  have hn : 0 < n := Nat.lt_of_lt_of_le (by decide) g.ready.large
  have pos : 0 < (n:ℝ) := by positivity
  have top : ρ*(n:ℝ) ≤ n := mul_le_of_le_one_left pos.le (by linarith [show 0 ≤ 1/(t:ℝ) by positivity])
  let j : Fin (n+1) := ⟨⌊ρ*(n:ℝ)⌋₊,Nat.lt_succ_of_le (Nat.floor_le_of_le top)⟩
  have left : Grid.point n j ≤ ρ :=
    (div_le_iff₀ pos).mpr (Nat.floor_le (mul_nonneg ((by positivity : 0 ≤ 1/(t:ℝ)).trans lo) pos.le))
  have right : ρ < Grid.point n j + 1/n := by
    rw [Grid.point,← add_div]
    exact (lt_div_iff₀ pos).mpr (Nat.lt_floor_add_one _)
  have fine := g.ready.choose_spec.2.1
  have on := (active_iff (by omega : 0 < t) hn j).mpr ⟨by linarith,by linarith⟩
  exact ⟨⟨j,on⟩, List.mem_map.mpr ⟨_,aspect_hit j on,rfl⟩,abs_le.mpr ⟨by linarith,by linarith⟩⟩

/-- This total extension is only used to specialize the analytic estimates
to the current page. The guarded program never calls it off the page. -/
theorem extend (j : Aspect n t) :
    ∃ f : Cascade.Compile.Reader n L (Grid.point n j.val) (catalogCost L (scaleCost L)),
      ∀ q hq ok, f q hq = (g.table j).build (g.label j) q hq ok := by
  have u (q : ℕ) (hq : Φ n ≤ q) :
      Nonempty (Realized n q L (Grid.point n j.val) (catalogCost L (scaleCost L))) := by
    let i := Book.select g.ready.large q hq
    obtain ⟨ok,seed⟩ := g.ready.choose_spec.2.2 j.val j.property _ i.property (Nat.le_of_lt_succ i.val.isLt)
    let h := metadata g.ready.large i.val.val L j.val
    have valid := h.filled ok (fun p => (seed p).choose) (fun p => (seed p).choose_spec)
    exact ⟨single g.ready.large (g.label j).time (g.label j).reserve (g.label j).lo
      (g.label j).hi q hq ⟨_,valid⟩⟩
  refine ⟨fun q hq => if ok : n*q ≤ (8*N).log2 then
      (g.table j).build (g.label j) q hq ok else Classical.choice (u q hq),?_⟩
  intro q hq ok
  exact dite_eq_left ok
end Input
end ThinMatmul.BudgetTransfer.Flat
