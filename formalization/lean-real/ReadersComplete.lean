import ReadersCompleteMap
import PackingComplete

/-! The common restriction in F.2 and the integer coefficient map in G.2.
All dimensions are independent of the interpolation orders. -/
set_option autoImplicit false
set_option maxRecDepth 6800
set_option maxHeartbeats 470000
namespace ThinMatmul.BudgetTransfer
open RunLoans MultiTensor PackedFourier SingleRun
open IntegralAlgebra ShortListScale Real
open Population (r ell)
noncomputable section
variable {n d L C M : ℕ} {ρ δ : ℝ} {a : Three n d M}

def OrdersFit (L : ℕ) (a : Three n d M) : Prop :=
  ∃ y u : ℕ, y+u+1 = 2^n ∧
    ∀ (R : Type) [Lean.Grind.CommRing R],
      (∀ l ∈ a.lists, Orders R n l) →
      Nonempty (Restriction
        ((PackedBranch.config (entries L n d) (RunLoans.initial L d)
          (fun _ : Fin (2*d) => MultiState.rootX y u)).tensor R)
        (OuterBlocks.simultaneous R (actualCopies L a) (final L a 1) (final L a 2) (final L a 0)))

theorem orders_fit (path : ClockPlan.Realization a) (paid : CoreResult L a) :
    OrdersFit L a := by
  refine ⟨path.y,path.u,path.size,?_⟩
  intro R ring supply
  let b := path.built
  have hn := b.hn
  let q := b.path.play (by omega)
    (fun _ h => (a.each (by omega) b.hm b.hd b.hu (b.agrees ▸ h)).1)
    (fun l h => supply l (b.agrees ▸ h)) (entries L n d) (RunLoans.initial L d)
  let v := Prepared.balance paid path.matchJobs
  have copies : actualCopies L a ≤ SingleRun.run n (entries L n d)
      (trace (path.ts++path.us++path.vs)) := by rw [b.agrees]; exact le_rfl
  exact ⟨q.thenDo (terminal _ copies (v 1) (v 2) (v 0) b.live)⟩

theorem padded_core (hn : 513 ≤ n) (hu : d ≤ n^5) (hz : M = 0)
    (bound : initialSlots L n d ≤ 2^(20000*Φ n)*finalArea L a) :
    Packed.space L n d ≤ finalArea L a * 2^(20002*Φ n) := by
  subst M
  rw [Nat.mul_comm (finalArea L a)]
  apply padded_area hn hu _ bound
  unfold SmoothOrders.reservation
  rw [Nat.mul_add,Nat.add_mul,Nat.one_mul]
  exact Nat.add_le_add_left (Nat.mul_div_le _ _) _

def MapFamily (ρ : ℝ) (L C n d M : ℕ) : Prop :=
  ∃ a : Three n d M,
    DimensionsAt ρ L a ∧ 0 < actualCopies L a ∧
    |logb 2 (actualCopies L a) - 2*L*d*scale n| ≤ 10264*d ∧
    (let loss := logb 2 ((rootArea L n d:ℝ)/(finalArea L a:ℝ))
     0 ≤ loss ∧ loss ≤ 20000*(Φ n:ℝ)) ∧
    OrdersFit L a ∧ MapAt n d (actualCopies L a) (final L a 1) (final L a 2) (final L a 0) C

/-- One family of dimensions gives the restrictions of Lemma F.2
for every permitted order, and the scaled integer formula of Lemma G.2
for an arbitrary excluded prime or none. -/
theorem first_input_map (hp : 0 < δ) (hh : δ ≤ 1/2) (hk : 184921 ≤ L) :
    ∃ C N : ℕ, ∀ n ≥ N, ∀ ρ : ℝ, δ ≤ ρ → ρ ≤ 1-δ →
    ∀ d : ℕ, Φ n ≤ d → d ≤ n^5 →
      MapFamily ρ L C n d 0 := by
  let C := 2*(7*L+10267+2) + 2*(2*(36*1001+120100)+8)
  have hc : 2*(7*L+10267+2) ≤ C := Nat.le_add_right _ _
  have big : 2*(36*1001+120100)+8 ≤ C/2 := by
    rw [Nat.le_div_iff_mul_le (by decide : 0 < 2), Nat.mul_comm]
    exact Nat.le_add_left ..
  obtain ⟨N,start⟩ := packing_batches hp hh hk
  refine ⟨C,max 513 N,?_⟩
  intro n large ρ lo hi d hd hu
  have hn : 513 ≤ n := le_trans (le_max_left ..) large
  obtain ⟨z,hz,g⟩ := start n (le_trans (le_max_right ..) large) ρ lo hi hn
  obtain ⟨⟨b⟩,est,pos,count,low,high,fit,area⟩ := g d hd hu
  have cap := padded_core hn hu hz area
  have map := routed_map (hn:=hn) (z:=z) hk hc big hd hu b.paid (le_min_iff.mp fit).1 cap
  rw [← hz]
  exact ⟨_,est,pos,count,⟨low,high⟩,orders_fit b.path b.paid,map⟩

end
end ThinMatmul.BudgetTransfer

