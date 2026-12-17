import CurveRoute
import ClockAddress
import ClockSeek
import ClockArchive

/-! A single packed job can always act on the first matching roots.
This removes the dependence on an existential placement in ClockPlan.Act.
The selected set need not coincide with any previous witness. -/
set_option autoImplicit false
set_option maxHeartbeats 900000
set_option maxRecDepth 5200
namespace ThinMatmul.Aspect.Splits.Mesh
open PackedBranch
open PackedHistory (Rank Active)
open ClockPlan
open MultiState (Split Shape)
open LiveCap.Computed
variable {s n m t : ℕ} {j : Job} {F G : Shapes s}
  {jobs : List Job} {A B : List Shape}

theorem order_axes (a : Layout s j) (x : MultiState.Block j.batch.s) :
    (List.ofFn (a.axes x)).Perm
      ((List.ofFn x.active).map (face j.batch j.sw) ++
      (List.ofFn a.rest).map (face j.batch j.sw)) := by
  rw [Layout.axes,orient_shape,← List.map_ofFn,← List.map_append]
  exact (perm_join ..).map _

private theorem cancel {u x y : List Shape} (h : (u++x).Perm (u++y)) : x.Perm y := by
  induction u with
  | nil => exact h
  | cons _ _ ih => exact ih h.cons_inv

theorem same_finish (a b : Layout s j) (e : a.start = b.start) :
    (List.ofFn a.finish).Perm (List.ofFn b.finish) := by
  have p := order_axes a (MultiState.parent j.batch.s j.a j.b j.r)
  have q := order_axes b (MultiState.parent j.batch.s j.a j.b j.r)
  rw [← Layout.start, e] at p
  have tail := cancel (p.symm.trans q)
  exact (order_axes a _).trans ((tail.append_left _).trans (order_axes b _).symm)

def eligible (F : Shapes s) (j : Job) :=
  (List.finRange s).filter (fun i => decide (F i = parentAt j))

theorem enough (a : Layout s j) (eq : F = a.start) :
    j.batch.s ≤ (eligible F j).length := by
  rw [←a.active.size]
  apply List.Nodup.length_le_of_subset a.active.distinct
  intro i hi
  exact List.mem_filter.mpr ⟨List.mem_finRange i,decide_eq_true
    ((congrFun eq i).trans (active_parent a i hi))⟩

def choose (F : Shapes s) (j : Job) (possible : ∃ a : Layout s j, F = a.start) :
    {a : Layout s j // F = a.start} := by
  have len : j.batch.s ≤ (eligible F j).length := by
    obtain ⟨a,e⟩ := possible
    exact enough a e
  let active : Active (Fin s) j.batch :=
    ⟨(eligible F j).take j.batch.s,((List.nodup_finRange _).filter _).take,
      by rw [List.length_take,min_eq_left len]⟩
  let u := layout j active F (fun _ hi => of_decide_eq_true
    (List.mem_filter.mp (List.mem_of_mem_take hi)).2)
  let p := Storage.frame u.val
  exact ⟨p.val,by rw [p.property]; exact u.property.2⟩

theorem play_front (h : Play (j::jobs) (List.ofFn F) B) :
    ∃ a : Layout s j, F = a.start := by
  cases h with
  | step first _ =>
    obtain ⟨a,e,_⟩ := first F (.refl _)
    exact ⟨a,e⟩

theorem play_tail (h : Play (j::jobs) (List.ofFn F) B)
    (a : Layout s j) (e : F = a.start) (k : Rank j.batch) :
    Play jobs (List.ofFn (a.next k)) B := by
  cases h with
  | step first tail =>
    obtain ⟨b,f,p⟩ := first F (.refl _)
    exact tail.reorder (((perm_next a k).trans (same_finish a b (e.symm.trans f))).trans p)
      (.refl _)

end ThinMatmul.Aspect.Splits.Mesh
