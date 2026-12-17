import ChainChartSpacePassive

/-! Run a window on the retained rectangle and clear every unused
parent coordinate. This last step costs one wire even with many
held histories, unused copies and rounding remainders. -/
namespace ThinMatmul.ChainRows.Prefix
open IntegralAlgebra WindowPower
open IntegralAlgebra.VectorBranch (Selected On)
open IntegralLayers (raw)
open SingleRun.Spare (reserved)
open ColumnX (padded)
open PackedHistory (History Batch)
open Panel (total total_congr)
noncomputable section
variable {m n D C P B : ℕ} {hm : 0 < m} {S X Y T : Type} {s : Schedule S}
  {xs : List X} {ys : List Y} {ts : List T} {l : List Batch} {u : Limit}
  {F : History l → Y → X → K hm} {G : History l → Y → T → K hm}

def includeCells (e : On ts ↪ On xs) {d : ℕ} {A : Type} :
    Cells d A ts ↪ Cells d A xs where
  toFun z := (z.1,z.2.1,e z.2.2)
  inj' := by
    intro a b eq
    obtain ⟨i,j⟩ := Prod.mk.inj eq
    obtain ⟨k,w⟩ := Prod.mk.inj j
    exact Prod.ext i (Prod.ext k (e.injective w))

theorem Parallel.pad (e : On ts ↪ On xs)
    (eq : ∀ w (y : On ys) (x : On ts), G w y.val x.val = F w y.val (e x).val)
    (off : ∀ w (y : On ys) (x : On xs), (∀ z, e z ≠ x) → F w y.val x.val = 0)
    (h : Parallel n D C P B s u ts ys G) : Parallel n D C P B s (wiring+u) xs ys F := by
  intro A p layout dst
  obtain ⟨src,g,run⟩ := h A p ((includeCells e).trans layout) ((includeCells e).trans dst)
  let mask := fun z => (locate dst z).bind fun a => (locate e a.2.2).map
    (fun t => dst (a.1,a.2.1,e t))
  let wire := Program.wire hm n D C P B s true mask
  refine ⟨src,wire.seq g,?_⟩
  intro data i j w v load x
  rw [show raw (wire.seq g).fs = raw g.fs ++ raw wire.fs from List.map_append,Layer.run_append]
  change Layer.run (raw (Graded.wire hm n D C P s mask).fs) _ _ = _
  rw [Graded.wire_eval]
  simp only [mask,locate_at,Option.bind_some]
  cases h₁ : locate e x with
  | some t =>
    obtain rfl := locate_some _ _ _ h₁
    refine (run data i j w v load t).trans (total_congr _ ?_)
    intro y hy
    exact congrArg (v y * ·) (eq w.val ⟨y,hy⟩ t)
  | none =>
    have miss : ∀ z, e z ≠ x := by
      rintro z rfl
      rw [locate_at] at h₁
      contradiction
    refine Eq.trans (Panel.total_zero ys).symm (total_congr _ ?_)
    intro y hy
    rw [off w.val ⟨y,hy⟩ x miss,Lean.Grind.Semiring.mul_zero]

end
end ThinMatmul.ChainRows.Prefix
