import ChainChartSpacePassive

/-! Runtime data at a single physical group. The grade and window
offsets are rational. Casting is confined to the soundness theorem. -/
set_option autoImplicit false
set_option maxRecDepth 4500
set_option maxHeartbeats 950000
namespace ThinMatmul.ChainRows.Prefix.Machine.Space
open IntegralAlgebra WindowPower
open Initial (radius reserve)
open PackedHistory (History Batch)
open VectorBranch (On Selected)
open ReaderPolicy (WindowData)
open Population (ell)
open MultiTensor (delta)
open scoped Classical
variable {m n D r : ℕ} {hm : 0 < m} {S X Y : Type}
  {xs : List X} {ys : List Y} {l : List Batch} {F : History l → Y → X → K hm}

theorem real_center (ms : List BlockVariance.Move) (x : BlockVariance.Tuple ms) :
    (BlockVariance.center ℚ ms x : ℝ) = BlockVariance.center ℝ ms x := by
  induction ms with
  | nil => simp [BlockVariance.center]
  | cons a l ih =>
    simp [BlockVariance.center,ih,BlockVariance.Move.centered,BlockVariance.Move.digit,
      ReaderSwap.bit]

noncomputable def realWindow {g : S → ℚ} (w : WindowData (E m) n r g) :
    WindowData (E m) n r (fun x => (g x : ℝ)) where
  X := w.X
  ref := w.ref
  classes := w.classes
  distinct := w.distinct
  readers := w.readers
  count := w.count
  part := w.part
  setup := w.setup
  common := w.common
  offset := fun x => w.offset x
  fixed := by
    intro x z
    rw [w.fixed,Rat.cast_add,BlockVariance.Reader.centered_eq,
      BlockVariance.Reader.centered_eq,real_center]

structure Recipe (n D : ℕ) (xs : List X) (ys : List Y) (F : History l → Y → X → K hm) where
  r : ℕ
  g : On xs → ℚ
  rows : Schedule (Carrier (radius n+1) r (On xs))
  e : ∀ j : History l, (Σ _ : Selected 0 j, On ys) ↪ On xs
  ws : List (History l → WindowData (E m) n r g)
  short : r ≤ 4*D
  enough : r ≤ reserve n D
  nd : rows.entries.Nodup
  law : Tests n D 7 rows.entries (4*ell n) (fun x => (g x.2 : ℝ))
  few : ws.length ≤ 2*ell n
  common : ∀ W ∈ ws, ∀ i j, (W i).reset.moves = (W j).reset.moves
  depth : ∀ W ∈ ws, ∀ j, (W j).reset.moves ≤ n^7
  small : ∀ W ∈ ws, ∀ j x, Edge.Selected (n^6) ((W j).setup x).control
  independent : ∀ j, WindowData.independent (ws.map (fun W => realWindow (W j)))
  live : ∀ j w y, WindowData.allowed (ws.map (fun W => realWindow (W j))) (e j ⟨w,y⟩)
  test : ∀ j (w : Selected 0 j) (y : On ys) (x : On xs),
    (extension hm).h.map (WindowData.totalMap (ws.map (fun W => realWindow (W j))) (delta (e j ⟨w,y⟩)) x) =
      F w.val y.val x.val

theorem Recipe.model (z : Recipe n D xs ys F) : Model n D xs ys F := by
  refine ⟨z.r,fun i => (z.g i : ℝ),z.rows,z.e,z.ws.map (fun w j => realWindow (w j)),z.short,z.enough,
    z.nd,z.law,(List.length_map _).le.trans z.few,?_,?_,?_,?_,?_,?_⟩
  · intro w hw
    obtain ⟨v,hv,rfl⟩ := List.mem_map.mp hw
    exact z.common v hv
  · intro w hw
    obtain ⟨v,hv,rfl⟩ := List.mem_map.mp hw
    exact z.depth v hv
  · intro w hw
    obtain ⟨v,hv,rfl⟩ := List.mem_map.mp hw
    exact z.small v hv
  · simp only [List.map_map]; exact z.independent
  · simp only [List.map_map]; exact z.live
  · simp only [List.map_map]; exact z.test
end ThinMatmul.ChainRows.Prefix.Machine.Space
