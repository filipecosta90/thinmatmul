import Adaptive
import RouteCompanions
import LiveTimed
import LiveRectangle
import ChainWindowResult

/-! One tree must work at every occurrence of a plan. Select it
before the held history is known. The two companion programs then
follow from the width and entry bounds of its frames. -/
namespace ThinMatmul.LiveChart
open IntegralAlgebra ChainRows.Prefix.Machine
open VectorBranch.Routed (Ready CropBounded)
open PackedBranch
open PackedBranch.Parallel (Flow)
open BudgetTransfer (Construction WindowEvaluation)
open LiveCap (Marked Site)
open Adaptive (cfg)
open scoped Classical
noncomputable section
variable {n d m s H : ℕ} {hm : 0 < m} {F G : Shapes s} {jobs : List Job}
    {V : Dots} {x : Pools} {q : Plan s jobs F G}

def Realizes (n d : ℕ) (f : Flow.Crop (K hm) s (returned jobs H V) q V) : Prop :=
  Ready n f.f ∧ ∀ I, 0 < I →
    Space.Retained n d ((config I V F).tensor (K hm)).xs
      ((config I (returned jobs H V) G).tensor (K hm)).xs
      (fun w => ((f.f.widen f.fit I).run w).maps.left)

def select (hm : 0 < m) (n d : ℕ) : Flow.Crop.Selector (K hm) :=
  fun {s H V _ _ jobs _} q _ _ =>
    if h : ∃ f : Flow.Crop (K hm) s (returned jobs H V) q V, Realizes n d f
    then some h.choose else none

theorem bounded (hm : 0 < m) (n d : ℕ) : CropBounded n (select hm n d) := by
  intro s H V F G jobs x q pos ok f pick
  simp only [select] at pick
  split at pick
  · rename_i h
    cases Option.some.inj pick
    exact h.choose_spec.1
  contradiction

theorem active (I : ℕ) (hi : 0 < I) (pos : 0 < H) (ok : Pooled jobs H V x)
    (ready : ∃ f : Flow.Crop (K hm) s (returned jobs H V) q V, Realizes n d f) :
    Space.ActiveBlock n d (Flow.Crop.reader (select hm n d)) I pos q ok := by
  unfold Space.ActiveBlock
  have pick : select hm n d q pos ok = some ready.choose := dite_eq_left ready
  rw [Flow.Crop.reader_block _ _ _ _ _ _ pick]
  exact ready.choose_spec.2 I hi

def RoutedBlocks : Prop :=
  ∀ {n d m s : ℕ} {F G : Shapes s} {jobs : List Job} {V : Dots} (hm : 0 < m)
    (z : Adaptive) (q : Plan s jobs F G)
    (u : Site n d s jobs V), Marked (cfg n z) u.chunk q →
      ∃ f : Flow.Crop (K hm) s (returned jobs (n^50) V) q V, Realizes n d f

theorem evaluate (h : RoutedBlocks) : WindowEvaluation := by
  refine ⟨184801,1001,0,le_rfl,le_rfl,?_⟩
  intro n _ hn d _ _ z a exist
  obtain ⟨b,good⟩ := LiveCap.timing (hn:=hn) (z:=Adaptive.zero z) (plain:=true) exist.some
  refine ⟨b,?_⟩
  intro p m w R small
  let pick : Flow.Crop.Selector (K R.1) := select R.1 n d
  refine ⟨Flow.Crop.reader pick,LiveCap.timed_windows b good R _ ?_,
    Or.inr (b.cropped_vectors R small pick le_rfl (bounded R.1 n d))⟩
  intro s bs U W g _ I _ _ hi jobs F G x V q ok u _ mark
  have hp : 0 < ChainRows.quotient n I bs := by
    unfold ChainRows.quotient
    rw [Body.wiresOf,PackedDigit.cross_length,PackedRestriction.tags_length,PackedRestriction.wire_count]
    unfold SingleRun.issued at hi
    exact Nat.pos_of_mul_pos_left hi
  exact active _ hp _ ok (h R.1 (Adaptive.zero z) q u mark)

theorem construction (h : RoutedBlocks) : Construction :=
  BudgetTransfer.construction_of_windows (evaluate h)

end
end ThinMatmul.LiveChart
