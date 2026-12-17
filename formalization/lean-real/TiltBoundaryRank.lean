import TiltBoundary
import StraightMatrix

/-! Rank lower bounds enter only as hypotheses. This module separates
the statement about an arbitrary field from its consequence for the
signed programs certified by the transfer. -/

set_option autoImplicit false

namespace ThinMatmul.Cascade
open Real Filter Topology Straight
open SharpBoundary (xi gap)
noncomputable section
universe u

/-- An expansion into products of three coefficient vectors. -/
def Decomposition (F : Type u) [Field F] (a b c r : ℕ) : Prop :=
  ∃ (T : Type) (s : Schedule T), s.entries.Nodup ∧ s.size = r ∧
    ∃ (X : Grid a b → T → F) (Y : Grid b c → T → F) (Z : Grid a c → T → F),
      ∀ i j k, (s.entries.map (fun t => Z k t * (X i t * Y j t))).sum =
        if i.1 = k.1 ∧ i.2 = j.1 ∧ j.2 = k.2 then 1 else 0

theorem decompose (F : Type u) [Field F] {a b c : ℕ} {P : MM a b c} (ok : P.Correct) :
    Decomposition F a b c P.products := by
  classical
  refine ⟨P.W,P.wires,P.nd,rfl,
    fun i t => ((P.x.eval (Transpose.basis (K:=Int) i) t:Int):F),
    fun j t => ((P.y.eval (Transpose.basis (K:=Int) j) t:Int):F),
    fun k t => ((P.z.eval (Transpose.basis (K:=Int) t) k:Int):F),?_⟩
  intro i j k
  have h := (ok (Transpose.basis i) (Transpose.basis j) k).trans (prodAt_basis i j k)
  rw [Bilinear.calcZ,P.z.matrix P.wires P.nd,ScanCircuit.sumOn] at h
  have e := congrArg (fun z : Int => (z:F)) h
  simpa only [Int.cast_list_sum,List.map_map,Function.comp_def,Int.cast_mul,
    apply_ite (fun z : Int => (z:F)),Int.cast_one,Int.cast_zero] using e

variable {F : Type u} [Field F] {ρ R η ε : ℝ} {es ds : ℕ → ℝ}

/-- The pointwise log-rank estimate cited in the manuscript, restricted
to columns as the smallest dimension. R absorbs a fixed loss in bits. -/
def RankFloor (F : Type u) [Field F] (ρ R : ℝ) : Prop :=
  ∀ᶠ N : ℕ in atTop, ∀ Δ : ℝ, 0 ≤ Δ → κ ρ+Δ ≤ min (2*(1-ρ)) (2*ρ) →
    ∀ r : ℕ, Decomposition F ⌈(N:ℝ)^(2*(1-ρ))⌉₊ ⌈(N:ℝ)^(2*ρ)⌉₊ ⌈(N:ℝ)^(κ ρ+Δ)⌉₊ r →
      (2:ℝ)^((2+Δ^2/(2*κ ρ*(κ ρ+Δ)))*logb 2 (N:ℝ)-R) ≤ r

theorem RankFloor.applies (h : RankFloor F ρ R) (lo : 0 < ρ) (hi : ρ < 1)
    (pos : ∀ᶠ N in atTop, 0 < ds N) (hs : Tendsto ds atTop (𝓝 0)) :
    ∀ᶠ N : ℕ in atTop, ∀ r : ℕ,
      Decomposition F ⌈(N:ℝ)^(2*(1-ρ))⌉₊ ⌈(N:ℝ)^(2*ρ)⌉₊ ⌈(N:ℝ)^(κ ρ+ds N)⌉₊ r →
      (2:ℝ)^((2+(ds N)^2/(2*κ ρ*(κ ρ+ds N)))*logb 2 (N:ℝ)-R) ≤ r := by
  have lp : 0 < 1-ρ := by linarith
  have left : 0 < 2*(1-ρ)-κ ρ := by unfold κ; nlinarith [mul_pos lp lp]
  have right : 0 < 2*ρ-κ ρ := by unfold κ; nlinarith [mul_pos lo lo]
  filter_upwards [h,pos,hs.eventually (gt_mem_nhds left),
    hs.eventually (gt_mem_nhds right)] with N act p a b
  exact act _ p.le (le_min (by linarith) (by linarith))

end
end ThinMatmul.Cascade
