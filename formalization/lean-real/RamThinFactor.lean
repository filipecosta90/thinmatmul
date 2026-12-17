import RamThinRound
import RamThinRatio

/-! A bounded template for a rounded root of the grouped matrix product. -/
namespace ThinMatmul.WordRAM
open Real Cascade Straight PackedRam
noncomputable section

variable {a b c d e f h t N : ℕ} {x y u v ρ ε δ R K A B γ : ℝ}


structure ThinShape (δ ρ ε y : ℝ) (d e f h t : ℕ) : Prop where
  pos : 0 < δ
  lo : δ ≤ ρ
  hi : ρ ≤ 1-δ
  gap : 0 < ε
  small : ε ≤ κ ρ
  scale : 0 < y
  large : 4 ≤ ε*y
  power : 0 < t
  row : 2*(1-ρ)*y ≤ lg d / t
  row' : lg d / t ≤ 2*(1-ρ)*y + 1
  col : 2*ρ*y ≤ lg f / t
  col' : lg f / t ≤ 2*ρ*y + 1
  inner : lg e / t ≤ (κ ρ-ε)*y
  lanes : lg h / t ≤ ε/4*y

def Factors (δ R : ℝ) := ∀ ρ ε y : ℝ, ∀ d e f h t : ℕ, ThinShape δ ρ ε y d e f h t →
    0 < d → 0 < e → 0 < f → ∀ g : ℕ, 0 < g → g ≤ h →
    ∃ a b c : ℕ, RoundedRoot d t a ∧ RoundedRoot e t b ∧ RoundedRoot (blocks f g) t c ∧
      0 < a ∧ 0 < c ∧ area a b c ≤ factorCost R (ε/4)*(a*c) ∧
      ∃ Q : MM a b c, Q.Correct ∧ Q.work ≤ factorCost R (ε/4)*(a*c)

theorem thin_factors (hd : 0 < δ) (hh : δ ≤ 1/2) : ∃ R : ℝ, 1 ≤ R ∧ Factors δ R := by
  have dp : 0 < δ/4 := by positivity
  obtain ⟨R,K,hr,_,supply⟩ :=
    (BudgetTransfer.three_step_circuit dp (by linarith) le_rfl).below_log dp
  refine ⟨R,hr,?_⟩
  intro ρ ε y d e f h t H d₀ e₀ f₀ g hg fit
  obtain ⟨a,ra,ha,al,au⟩ := rounded_shape H.power d₀
  obtain ⟨b,rb,hb,_,bu⟩ := rounded_shape H.power e₀
  obtain ⟨c,rc,hc,cl,cu⟩ := grouped_shape H.power f₀ hg fit
  obtain ⟨x,r,lo,hi,xp,sm,eqA,eqC,room⟩ := factor_ratio (u:=lg a) (v:=lg c) (w:=lg b)
    H.pos H.lo H.hi H.gap H.small H.scale H.large (H.row.trans al)
    (by linarith only [H.row',au]) (by linarith only [H.col,H.lanes,cl])
    (by linarith only [H.col',cu]) (by linarith only [H.inner,bu]) (lg_nonneg hb)
  have ep := div_pos H.gap (by norm_num : (0:ℝ)<4)
  exact ⟨a,b,c,ra,rb,rc,ha,hc,
    any_factor (supply r _ x lo hi ep sm xp) ep xp ha hb hc eqA eqC room⟩

end
end ThinMatmul.WordRAM
