import PrintSelection

/-! The cast of a window changes only its grade. It leaves the
selected row of every local program unchanged. -/
set_option autoImplicit false
set_option maxRecDepth 6400
set_option maxHeartbeats 1100000
set_option cleanup.letToHave false
namespace ThinMatmul.ChainRows.Prefix.Machine.Space
open IntegralAlgebra IntegralLayers WindowPower BudgetTransfer
open ReaderPolicy (WindowData)
open Layer WindowShear BlockVariance.Reader GradedMoments
attribute [local instance] Lean.Grind.Semiring.natCast
variable {m n D C P B Q r h τ : ℕ} {hm : 0 < m} {A T S X Y : Type}
    {s : Schedule S} {u : Limit} {g : T → ℚ}


theorem bundle_eq {I : X → Type} {p : Partition S I} {gf : S → ℝ} {gq : S → ℚ}
    (x : Bundle (E m) P gf p) (y : Bundle (E m) P gq p)
    (ref : x.ref = y.ref)
    (eq : ∀ i, (x.localRun i).steps = (y.localRun i).steps) :
    x.steps = y.steps := by
  apply List.ext_getElem
  · rw [x.length,y.length,Bundle.first,Bundle.first,ref,eq]
  · intro i hi hj
    unfold Bundle.steps at hi hj ⊢
    rw [List.getElem_map,List.getElem_map,List.getElem_ofFn,List.getElem_ofFn]
    apply congrArg p.step
    funext t
    apply Option.some.inj
    unfold Bundle.localStep
    rw [← List.getElem?_eq_getElem,← List.getElem?_eq_getElem,eq]

theorem reset_eq (h : ℕ) (hn : 2 ≤ n) (w : WindowData (E m) n r g) :
    ((realWindow w).reset.tape fieldBias h hn).steps =
    (w.reset.tape fieldBias h hn).steps :=
  bundle_eq ((realWindow w).reset.bundle fieldBias h hn) (w.reset.bundle fieldBias h hn)
    rfl (fun _ => stage_eq h hn _)

theorem tape_eq (h : ℕ) (hn : 2 ≤ n) (ws : List (WindowData (E m) n r g)) :
    (Machine.tape h hn (ws.map realWindow)).steps =
    (Reset.sequence Layer.fieldBias h hn (ws.map WindowData.reset)).steps := by
  induction ws with
  | nil => rfl
  | cons w ws ih =>
    change ((realWindow w).reset.tape fieldBias h hn).steps ++
      (Machine.tape h hn (ws.map realWindow)).steps =
      (w.reset.tape fieldBias h hn).steps ++
      (Reset.sequence Layer.fieldBias h hn (ws.map WindowData.reset)).steps
    rw [reset_eq,ih]

end ThinMatmul.ChainRows.Prefix.Machine.Space
