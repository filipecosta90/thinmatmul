import BorderIncrement

/-! Chamber control before rounding the delivered copies to grid keys. -/
set_option autoImplicit false
noncomputable section
namespace ThinMatmul.Border.Series.Guard
open Real

theorem raw_cap {s F H : ℕ} {S : Series s} {V : Box} {w : List Bool} {u : ℝ}
    (g : S.Guard V w F H u) (divide : F∣H) (i : Fin 3) :
    logb 2 (S.deliver V (repeated H) (Grid.span F H) w i) ≤
      logb 2 (V i) + S.score w i + logb 2 F + 7 := by
  have hf := g.scale
  have hp : 0<H := Nat.cast_pos.mp g.height
  have v (j) := lt_of_lt_of_le (pow_pos hp 2) (g.funds j)
  have cap := Nat.le_of_dvd hp divide
  have t := Grid.range hf
  have r : S.Rounded V (repeated H) (Grid.span F H) w
      (S.deliver V (repeated H) (Grid.span F H) w) (Grid.loss F) (Grid.perSplit F s) :=
    ⟨g.controlled,fun _ => mul_le_of_le_one_left (Nat.cast_nonneg _) (sub_le_self _ t.1),
      fun _ => le_rfl⟩
  have e := (abs_le.mp (r.increment t.2 (Grid.span_pos hf cap) v i)).2
  unfold repeated at e ⊢
  rw [Grid.debit_eq hf cap divide] at e
  have h : 0 ≤ logb 2 F :=
    logb_nonneg (by norm_num) (by exact_mod_cast (show 1≤F by omega))
  unfold Grid.debit at e
  split at e <;> linarith only [e,t.2,h]
end ThinMatmul.Border.Series.Guard
