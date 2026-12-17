import ChainResetPassive

/-! The passive construction preserves all local size tests and
inherits the outer grade law on each copy of the active carrier. -/
namespace ThinMatmul.ChainRows.Prefix.Machine.Passive
open IntegralAlgebra WindowPower
open ReaderPolicy (WindowData)
open BudgetTransfer (GradeLaw)
open scoped Classical
noncomputable section
attribute [local instance] Lean.Grind.Semiring.natCast
variable {m n D C r h τ : ℕ} {A T : Type} {g : T → ℝ}
    (c : A) (s : Schedule A) (nd : s.entries.Nodup)
    (ws : List (A → WindowData (E m) n r g))
    (common : ∀ w ∈ ws, ∀ i, (w i).reset.moves = (w c).reset.moves)

def onCarrier (h r : ℕ) : Partition (Carrier h r (A × T)) (fun _ : A => Carrier h r T) where
  put i z := (z.1,i,z.2)
  get y := ⟨y.2.1,y.1,y.2.2⟩
  left _ _ := rfl
  right _ := rfl

theorem grades (hn : 2 ≤ n) (h : ℕ) (few : r ≤ n^C) (short : r ≤ 4*D)
    (rows : Schedule (Carrier (h+1) r (A × T))) (ndrows : rows.entries.Nodup)
    (pos : 0 < τ)
    (sx : Schedule (Carrier (h+1) r T)) (sx_nd : sx.entries.Nodup)
    (outer : Tests n D C sx.entries τ (g ∘ Prod.snd)) :
    ∀ b ∈ (tape h hn (join c s nd ws common)).bands τ pos,
      GradeLaw n D C b rows.entries := by
  apply Machine.grades _ hn h few short rows ndrows pos
  exact Machine.partition (onCarrier (h+1) r) rows (fun _ => sx) s ndrows nd
    (fun _ => sx_nd) (fun _ => outer)

theorem local_rows (P : ∀ {l : List (BlockVariance.Reader (E m) n)},
    BlockVariance.Reader.Stage l → Prop)
    (ok : ∀ i, ∀ W ∈ ws.map (· i), ∀ x, P (W.stage x)) :
    ∀ W ∈ join c s nd ws common, ∀ x, P (W.stage x) := by
  intro W hW
  obtain ⟨w,_,rfl⟩ := List.mem_map.mp hW
  rintro ⟨i,x⟩
  exact ok i (w.val i) (List.mem_map.mpr ⟨w.val,w.property,rfl⟩) x

theorem local_moves (P : ℕ → Prop) (ok : ∀ W ∈ ws.map (· c), P W.reset.moves) :
    ∀ W ∈ join c s nd ws common, P W.reset.moves := by
  intro W hW
  obtain ⟨w,_,rfl⟩ := List.mem_map.mp hW
  exact ok (w.val c) (List.mem_map.mpr ⟨w.val,w.property,rfl⟩)

end
end ThinMatmul.ChainRows.Prefix.Machine.Passive
