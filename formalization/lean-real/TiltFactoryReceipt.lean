import TiltFactory
import TiltFactoryStorage

/-! Tabulation operates on the same rows as the direct exporter.
The two casts below only transport dimensions and the selected
modulus, with computation at the repaid dimensions. -/
set_option autoImplicit false
set_option maxRecDepth 6800
set_option maxHeartbeats 1600000
set_option cleanup.letToHave false
namespace ThinMatmul.BudgetTransfer.Flat.Tilt
open IntegralAlgebra SmoothOrders SingleRun ShortListScale Writing
open PackedBranch.Parallel (Flow)
open RunLoans
open private bare_eq from TiltFactoryRender
variable {n d L M t N D I x y k m B C q : ℕ}
  {hn : 513 ≤ n} {j : Fin (n+1)}
  (hl : 184921 ≤ L) (hd : Φ n ≤ d) (hu : d ≤ n^5)
  (g : Marks hn d L j M) (i : choices n)

def stageView (u : Kits hl hd hu g i) :=
  let pick : Flow.Crop.Selector (K (code (hn:=hn) (j:=j) (M:=M) hd hu i).1) :=
    LiveCap.Inventory.select (code (j:=j) (hn:=hn) (M:=M) hd hu i).1 hn (choice j M)
  relay pick u.1 u.2 (2^(tiltBits n d M+2*Φ n)) (room hl hd hu g i)

def physical (u : Kits hl hd hu g i) :
    let h := header hn d L j M
    View h.I h.x h.y h.k (h.modulus i) := by
  rw [header_eq]
  dsimp only
  unfold Header.modulus
  dsimp only
  rw [get_record]
  let a := trace hn d j M
  let r : View (actualCopies L a) (sideLength L a 1) (sideLength L a 2) (sideLength L a 0)
      (IntegralPlain.chosen a i) := cast (by simp only [side_eq]; rfl) (stageView hl hd hu g i u)
  exact cast (by simp only [side_eq]; rfl) r.withoutMasks

private theorem moved {I' x' y' k' m' : ℕ} (e : View I x y k m = View I' x' y' k' m')
    (f : {a : Data I x y k m // a.WideValid n d C M ∧ a.tests = []} =
      {a : Data I' x' y' k' m' // a.WideValid n d C M ∧ a.tests = []})
    (w : View I' x' y' k' m')
    (a : {a : Data I' x' y' k' m' // a.WideValid n d C M ∧ a.tests = []})
    (ei : I = I') (ex : x = x') (ey : y = y') (ek : k = k') (em : m = m') :
    (e.mpr w).extract = (f.mpr a).val ↔ w.extract = a.val := by
  subst I' x' y' k' m'
  rfl

private theorem movedBounds {I' x' y' k' m' : ℕ} (e : View I x y k m = View I' x' y' k' m')
    (w : View I' x' y' k' m')
    (ei : I = I') (ex : x = x') (ey : y = y') (ek : k = k') (em : m = m') :
    ((e.mpr w).Small B ∧ Ready (e.mpr w).extract B) ↔
      (w.Small B ∧ Ready w.extract B) := by
  subst I' x' y' k' m'
  rfl

private theorem raw_view {a b c : ℕ} (ha : a = x) (hb : b = y) (hc : c = k)
    (v : View I x y k m) :
    cast (by rw [ha,hb,hc])
      (cast (by rw [ha,hb,hc]) v : View I a b c m).withoutMasks = v.withoutMasks := by
  subst a b c
  rfl

theorem physical_eq (hm : M^2 ≤ n) (u : Kits hl hd hu g i) :
    (physical hl hd hu g i u).extract = (emit hl hd hu g i hm u).val := by
  let a := trace hn d j M
  unfold physical emit
  dsimp only [id]
  apply (moved _ _ _ _ rfl (side_eq L a 1) (side_eq L a 2) (side_eq L a 0) rfl).mpr
  apply (moved _ _ _ _ rfl rfl rfl rfl (congrFun (get_record (primes n)
    (IntegralPlain.chosen a)) i)).mpr
  rw [raw_view (side_eq L a 1) (side_eq L a 2) (side_eq L a 0)]
  exact (bare_eq _ _ _ (side_eq L a 1) (side_eq L a 2) (side_eq L a 0)
    (stageView hl hd hu g i u)).symm

theorem physical_bounds (hm : M^2 ≤ n) (u : Kits hl hd hu g i)
    (p : WideList.Parameters n (Φ n) q t d)
    (deg : Degree n L (catalogCost L (scaleCost L)) (D*n))
    (guard : 2^(n*q) ≤ N) :
    let v := physical hl hd hu g i u
    v.Small (viewBase (scaleCost L) D N) ∧ Ready v.extract (viewBase (scaleCost L) D N) := by
  let a := trace hn d j M
  let v := stageView hl hd hu g i u
  unfold physical
  dsimp only [id]
  apply (movedBounds _ _ rfl (side_eq L a 1) (side_eq L a 2) (side_eq L a 0) rfl).mpr
  apply (movedBounds _ _ rfl rfl rfl rfl (congrFun (get_record (primes n)
    (IntegralPlain.chosen a)) i)).mpr
  rw [raw_view (side_eq L a 1) (side_eq L a 2) (side_eq L a 0)]
  have valid : v.withoutMasks.extract.WideValid n d (scaleCost L) M := by
    rw [← bare_eq _ _ _ (side_eq L a 1) (side_eq L a 2) (side_eq L a 0) v]
    exact (render_valid hl hd hu g i hm u).1
  let b := plan hl hd hu g
  let R := code (hn:=hn) (j:=j) (M:=M) hd hu i
  have base : Fits (actualCopies L a) (final L a 1) (final L a 2) (final L a 0) :=
    ⟨b.positive,g.est.pos 0,g.fit⟩
  have h0 : 0 < (n:ℝ) := by exact_mod_cast p.positive.1
  have lo : 0 ≤ Grid.point n j := by unfold Grid.point; positivity
  have hi : Grid.point n j ≤ 1 := (div_le_one h0).mpr (by exact_mod_cast Nat.le_of_lt_succ j.isLt)
  obtain ⟨cp,sides⟩ := dimensions g.est ((choice j M).hm n) hn (by omega) lo hi p deg guard
  have vc := b.path.built.spare_vector_cost R b.paid b.path.matchJobs b.big
    (crop (hn:=hn) (j:=j) (M:=M) hd hu i)
  have el : (Prepared.vectors R L b.roots).length = 2*d := vc.2.1
  have pos : 0 < (Prepared.vectors R L b.roots).length := by
    rw [el]; have := p.large.trans hd;omega
  have len : 0 < v.Y.length ∧ 0 < v.Z.length := by
    simp only [v,stageView,relay,List.length_append]
    constructor <;> apply Nat.add_pos_right <;> erw [List.length_map,List.length_map] <;> exact pos
  exact v.withoutMasks.wide_bounds hn hm (by unfold scaleCost; omega) p base
    ((order_code a hn ((choice j M).hm n) b.path.built.hd hu).2.1 i) valid rfl guard
    ⟨cp,sides 1,sides 2⟩ len.1 len.2

end ThinMatmul.BudgetTransfer.Flat.Tilt
