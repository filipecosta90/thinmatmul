import TiltFactoryRender

/-! An executable page for every aspect, depth and admissible tilt,
using one and the same choice of jobs for the three sparse maps. -/
set_option autoImplicit false
set_option maxRecDepth 6700
set_option maxHeartbeats 2100000
set_option cleanup.letToHave false

namespace ThinMatmul.BudgetTransfer.Flat.Tilt
open SingleRun RunLoans ShortListScale SmoothOrders
variable {n d L M t : ℕ} {hn : 513 ≤ n} {j : Fin (n+1)}

theorem filled (hl : 184921 ≤ L) (hd : Φ n ≤ d) (hu : d ≤ n^5)
    (g : Marks hn d L j M) (hm : M^2 ≤ n)
    (f : ∀ i, (header hn d L j M).Program i)
    (ok : ∀ i, (f i).WideValid n d (scaleCost L) M ∧ (f i).tests = []) :
    let e := (header hn d L j M).fill f
    e.WideValid d (scaleCost L) L M (Grid.point n j) ∧ ∀ i, (e.cell i).2.tests = [] := by
  let a := trace hn d j M
  let h := header hn d L j M
  let e := h.fill f
  have cell : e.cell = fun i => ⟨h.modulus i,f i⟩ :=
    get_record (primes n) (fun i => (⟨h.modulus i,f i⟩ : Σ m, Data h.I h.x h.y h.k m))
  have fits : Fits e.I e.x e.y e.k := by
    change Fits h.I h.x h.y h.k
    dsimp only [h,header]
    rw [side_eq,side_eq,side_eq]
    exact ⟨(plan hl hd hu g).positive,g.est.pos 0,g.fit⟩
  have origin : ∃ v : Three n d ((choice j M).M n), DimensionsAt (Grid.point n j) L v ∧
      e.I = actualCopies L v ∧ e.x = final L v 1 ∧ e.y = final L v 2 ∧
      e.k = final L v 0 ∧ e.modulus = IntegralPlain.chosen v := by
    refine ⟨a,g.est,rfl,side_eq L a 1,side_eq L a 2,side_eq L a 0,?_⟩
    funext i
    rw [Entry.modulus,cell]
    exact congrFun (get_record (primes n) (IntegralPlain.chosen a)) i
  change e.WideValid _ _ _ _ _ ∧ ∀ i, (e.cell i).2.tests = []
  refine ⟨⟨fits,?_,?_⟩,?_⟩
  · intro i
    rw [cell]
    exact (ok i).1
  · exact Eq.mp (congrArg (fun m => ∃ v : Three n d m, DimensionsAt (Grid.point n j) L v ∧
        e.I = actualCopies L v ∧ e.x = final L v 1 ∧ e.y = final L v 2 ∧
        e.k = final L v 0 ∧ e.modulus = IntegralPlain.chosen v) (choice_eq j hm)) origin
  · intro i
    rw [cell]
    exact (ok i).2

namespace Paid
variable (h : Paid n t L) (hl : 184921 ≤ L) (j : Aspect n t)
  (M : ℕ) (hm : M^2 ≤ n) (d : ℕ) (hd : Φ n ≤ d) (hu : d ≤ n^5)

def build :
    {D : Entry n // D.WideValid d (scaleCost L) L M (Grid.point n j.val) ∧
      ∀ i, (D.cell i).2.tests = []} := by
  let g := h.job j.val j.property M hm d hd hu
  let programs := fun i => emit hl hd hu g i hm (kits hl hd hu g i)
  let f := fun i => (programs i).val
  exact ⟨(header h.large d L j.val M).fill f,
    filled hl hd hu g hm f (fun i => (programs i).property)⟩

def entry : {D : Entry n // D.WideValid d (scaleCost L) L M (Grid.point n j.val)} :=
  let w := h.build hl j M hm d hd hu
  ⟨w.1,w.2.1⟩

theorem no_masks (i : choices n) :
    (((h.entry hl j M hm d hd hu).1.cell i).2.tests) = [] :=
  (h.build hl j M hm d hd hu).2.2 i

end Paid

end ThinMatmul.BudgetTransfer.Flat.Tilt
