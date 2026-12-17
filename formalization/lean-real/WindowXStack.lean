import ChainStageStack
import WindowTestBit
import WindowInput
namespace ThinMatmul.ChainRows.Prefix
open IntegralAlgebra
open IntegralAlgebra.VectorBranch (Fixed Selected On fixed_of_numbers)
open PackedHistory (History Batch all numbers empty)
open PackedRestriction (Slot Dimensions Tag Wire Dot Row insertRow tags)
open PackedReserve (Within)
open PackedBranch (unpack)
open IntegralLayers (raw)
open Panel (total)
open SingleRun.Spare (reserved)
open ColumnX (padded)
open MultiState (Coord schedule schedule_nd)
open BodyColumns (Grid)

variable {m n D C P B b c d u N I U V t base : ℕ} {hm : 0 < m} {l : List Batch}
  {A M L R : Dimensions} {cap : PackedReserve.Within d M R} {s₀ : Slot → Wire M d → K hm}
  {S X Y Z : Type} {xs : List X} {ys : List Y} {zs : List Z}
  {s : Schedule S} {w : Limit}


set_option maxHeartbeats 900000 in
@[macro_inline] def RunsParallel.masked [DecidableEq S] [DecidableEq Y]
    (grid : Grid hm c b d (PackedRestriction.sizes base l) L M R cap 0 s₀)
    (point : Slot → Wire R d) (at_grid : ∀ i, point i = grid.place i)
    (wide : PackedRestriction.Wide base l d)
    (take : Z → History l × Y × Dot)
    (mem : ∀ z ∈ zs, (take z).2.1 ∈ ys)
    (eq : ∀ j : Tag l × Slot, ∀ x y,
      (insertRow base 0 (take x).1 (take x).2.2 j : K hm) ≠ 0 →
      (insertRow base 0 (take y).1 (take y).2.2 j : K hm) ≠ 0 →
      numbers base empty (take x).1 0 = numbers base empty (take y).1 0 ∧
        ((take x).1 = (take y).1 → (take x).2.1 = (take y).2.1 → x = y))
    (returns : ∀ z, (take z).2.2 ∈ PackedRestriction.returning d L 0)
    {F : History l → Y → X → K hm}
    (hf : RunsParallel n D C P B s w xs ys F) (nd : ys.Nodup) (nz : zs.Nodup) (hb : 4 ≤ base)
    (room : BlockAddr (padded n D*u) xs (tags base l) R d ↪ S)
    (dst : BlockAddr (reserved n D*u) xs (tags base l) R d ↪ S)
    (q : Ports (reserved n D*u) zs S) :
    RunRibbon n D C P B s true (w+wiring) dst q grid (fun x j =>
      Body.staged base 0 j zs take (fun h y => F h y x)) := by
  let ports := fun z : Cells (reserved n D) (Lane u base l R d) zs =>
      q (finProdFinEquiv (z.1,z.2.1.1),z.2.2)
  let query := fun k : Lane u base l R d => (⟨fun z => (take z).1,fun z => (take z).2.1,
    fun z => Recover.detect hm base 0 point (take z).1 (take z).2.2 k.2.1.val k.2.2⟩ : Query Y Z l)
  have correct : ∀ k, (query k).Correct (mask grid take mem eq hb k.2.1.val k.2.2) := fun k => ⟨rfl,rfl,fun z =>
    Recover.detect_ok grid point at_grid hb wide _ _ (returns z) _ _⟩
  let lane : Schedule (Lane u base l R d) := (Schedule.fin u).pair ((keys (tags base l)).pair
    ⟨PackedRestriction.wires R d, PackedReserve.wires_all R d⟩)
  let run := hf.feed (collect lane) (collect_nd lane) nd nz (rearrange room) (rearrange dst)
    ports (fun t => mask grid take mem eq hb t.2.1.val t.2.2) query correct
  refine ⟨run.val,run.property.1,?_⟩
  intro v data hv i x j z
  obtain ⟨⟨k,h⟩,rfl⟩ := finProdFinEquiv.surjective i
  have e := run.property.2 v (fun i a => data (finProdFinEquiv (i,a.1)))
    (fun i a y => hv _ _ y.property) k (h,j,z) x
  refine e.trans ?_
  unfold mask BodyColumns.Grid.load
  split
  · rfl
  · simp only [Lean.Grind.Semiring.zero_mul,Lean.Grind.Semiring.mul_zero,Panel.total_zero]


@[macro_inline] def RunsParallel.stages [DecidableEq S]
    (grid : Grid hm c b d (PackedRestriction.sizes base l) L M R cap 0 s₀)
    (point : Slot → Wire R d) (at_grid : ∀ i, point i = grid.place i)
    (wide : PackedRestriction.Wide base l d)
    {f : Fin t → ℕ} {F : History l → Coord I U V t → X → K hm}
    (hf : RunsParallel n D C P B s w xs (schedule I U V f) F) (hb : 4 ≤ base)
    (room : BlockAddr (padded n D*u) xs (tags base l) R d ↪ S)
    (dst : BlockAddr (reserved n D*u) xs (tags base l) R d ↪ S)
    (q : Ports (reserved n D*u)
      (schedule (I*(all l).length) (U*(PackedRestriction.box (L 2) d).length) (V*(PackedRestriction.box (L 1) d).length) f) S) :
    RunRibbon n D C P B s true (w+wiring) dst q grid (fun x j =>
      Body.staged base 0 j (schedule (I*(all l).length) (U*(PackedRestriction.box (L 2) d).length) (V*(PackedRestriction.box (L 1) d).length) f)
        (unpack l (PackedRestriction.box (L 2) d) (PackedRestriction.box (L 1) d)) (fun h y => F h y x)) :=
  hf.masked grid point at_grid wide (unpack l (PackedRestriction.box (L 2) d) (PackedRestriction.box (L 1) d)) (take_mem l (PackedRestriction.box (L 2) d) (PackedRestriction.box (L 1) d) f)
    (insert_eq l (PackedRestriction.box (L 2) d) (PackedRestriction.box (L 1) d) (PackedRestriction.box_nd ..) (PackedRestriction.box_nd ..) base 0)
    (fun _ => MultiTensor.mem_pair (PackedBranch.choose_mem ..) (PackedBranch.choose_mem ..)) (schedule_nd ..) (schedule_nd ..) hb room dst q

end ThinMatmul.ChainRows.Prefix

