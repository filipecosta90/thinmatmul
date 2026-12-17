import WindowViewLimit
import SeedEmit
import TrialStation
import SeedUpdates

/-! For an arbitrary retained page, tabulation runs on the actual three
programs supplied by the Kit. The exported program equals the ordinary
emitter including its exact dependent header and validity certificate. -/
set_option autoImplicit false
set_option maxRecDepth 7200
set_option maxHeartbeats 2800000
set_option cleanup.letToHave false
namespace ThinMatmul.BudgetTransfer.Flat
open IntegralAlgebra SmoothOrders SingleRun ShortListScale IntegerChoice
open RunLoans
open PackedBranch.Parallel (Flow)
open Cascade.Compile
variable {n d L t D N : ℕ} {hn : 513 ≤ n} {j : Fin (n+1)}
  (hl : 184921 ≤ L) (hd : Φ n ≤ d) (hu : d ≤ n^5)
  (g : Marks hn d L j) (i : choices n)

attribute [local csimp] ChainRows.Runtime.width_eq

private def viewOf (u : Kits hl hd hu g i) :=
  let pick : Flow.Crop.Selector (K (code (hn:=hn) (j:=j) hd hu i).1) :=
    LiveCap.Inventory.select (code (j:=j) (hn:=hn) hd hu i).1 hn
      (Adaptive.zero (binary j n n))
  relay pick u.1 u.2 (2^(tiltBits n d 0+2*Φ n)) (room hl hd hu g i)

private theorem value (u : Kits hl hd hu g i) :
    (viewOf hl hd hu g i u).extract = render hl hd hu g i u := by
  let a := script hn d j
  exact (View.export_eq _ _ _ (side_eq L a 1) (side_eq L a 2) (side_eq L a 0)
    (viewOf hl hd hu g i u)).symm

private theorem nonempty (u : Kits hl hd hu g i) :
    0 < (viewOf hl hd hu g i u).Y.length ∧ 0 < (viewOf hl hd hu g i u).Z.length := by
  let b := plan hl hd hu g
  let R := code (hn:=hn) (j:=j) hd hu i
  have vc := b.path.built.spare_vector_cost R b.paid b.path.matchJobs b.big
    (crop (hn:=hn) (j:=j) hd hu i)
  have el : (Prepared.vectors R L b.roots).length = 2*d := vc.2.1
  have pos : 0 < (Prepared.vectors R L b.roots).length := by
    have := (parameters hn hd).large.trans hd
    rw [el];omega
  simp only [viewOf,relay,List.length_append]
  constructor <;> apply Nat.add_pos_right <;> erw [List.length_map, List.length_map] <;> exact pos

private def stamp
    (a : Data (actualCopies L (script hn d j)) (final L (script hn d j) 1)
      (final L (script hn d j) 2) (final L (script hn d j) 0) (IntegralPlain.chosen (script hn d j) i))
    (valid : a.Valid n d (scaleCost L)) :
    {w : (metadata hn d L j).Program i // w.Valid n d (scaleCost L)} := by
  rw [description]
  dsimp only
  unfold Header.Program Header.modulus
  dsimp only
  rw [get_record]
  exact ⟨a,valid⟩

private theorem stamp_ok (u : Kits hl hd hu g i) :
    stamp i (render hl hd hu g i u) (render_valid hl hd hu g i u) = emit hl hd hu g i u := rfl

private theorem page_small (h : Paid n t L) (hl : 184921 ≤ L)
    (deg : Degree n L (catalogCost L (scaleCost L)) (D*n))
    (j : Aspect n t) (a : PageIndex n N) (i : choices n)
    (u : Kits hl (depthIndex a).property (Nat.le_of_lt_succ (depthIndex a).val.isLt)
      (h.job j.val j.property _ (depthIndex a).property (Nat.le_of_lt_succ (depthIndex a).val.isLt)) i) :
    (viewOf hl _ _ _ i u).Small (viewBase (scaleCost L) D (8*N)) := by
  have hd : Φ n ≤ depth a := (depthIndex a).property
  have hu : depth a ≤ n^5 := Nat.le_of_lt_succ (depthIndex a).val.isLt
  let job := h.job j.val j.property _ hd hu
  have p : WideList.Parameters n (Φ n) (depth a) 1 (depth a) := by
    have r := parameters h.large hd
    unfold BudgetTransfer.depth copies at r
    rw [unit_power h.large a] at r
    simpa [ScanCost.cutoff] using r
  obtain ⟨v⟩ := Input.available hl (h.ready hl) N
  have s := (v.valid j a).fits
  have bd := (v.materialize j a).base_power (v.valid j a) h.large h.time
    (v.label j).reserve (v.label j).lo (v.label j).hi p deg (page_budget h.large a)
  simp only [Input.materialize,Header.fill,description] at s bd
  have valid := render_valid hl hd hu job i u
  rw [← value hl hd hu job i u] at valid
  obtain ⟨py,pz⟩ := nonempty hl hd hu job i u
  exact (viewOf hl hd hu job i u).small h.large h.time p s
    ((order_code (script h.large (depth a) j.val) h.large (by simp)
      (by rw [Nat.mul_assoc];exact hd) hu).2.1 i)
    valid (page_budget h.large a) bd py pz

def Paid.receipt (h : Paid n t L) (hl : 184921 ≤ L)
    (deg : Degree n L (catalogCost L (scaleCost L)) (D*n))
    (j : Aspect n t) (a : PageIndex n N) (i : choices n)
    (u : Kits hl (depthIndex a).property (Nat.le_of_lt_succ (depthIndex a).val.isLt)
      (h.job j.val j.property _ (depthIndex a).property (Nat.le_of_lt_succ (depthIndex a).val.isLt)) i) :
    {run : ({w : (metadata h.large (depth a) L j.val).Program i //
      w.Valid n (depth a) (scaleCost L)}) × ℕ //
      run.1 = emit hl _ _ _ i u ∧ run.2 ≤ viewLimit (scaleCost L) D (8*N)} := by
  let hd : Φ n ≤ depth a := (depthIndex a).property
  let hu : depth a ≤ n^5 := Nat.le_of_lt_succ (depthIndex a).val.isLt
  let g := h.job j.val j.property _ hd hu
  let b := (viewOf hl hd hu g i u).priced (page_small h hl deg j a i u)
  have eq := b.ok.trans (value hl hd hu g i u)
  have valid : b.out.1.Valid n (depth a) (scaleCost L) :=
    eq.symm ▸ render_valid hl hd hu g i u
  refine ⟨(stamp i b.out.1 valid,b.out.2),?_,b.paid⟩
  dsimp only
  apply Eq.trans _ (stamp_ok hl hd hu g i u)
  congr 1

end ThinMatmul.BudgetTransfer.Flat
