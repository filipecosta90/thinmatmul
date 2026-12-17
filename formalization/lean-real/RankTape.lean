import GapRankThin
import MeshMeter

/-! Charge the crop and the change of orientation as well as the
rank-constrained search. Both transformations use the same tariff
as the corresponding steps of the general integer compiler. -/
set_option autoImplicit false
set_option maxHeartbeats 1300000
set_option maxRecDepth 7200
set_option cleanup.letToHave false
namespace ThinMatmul.WordRAM
open Real Cascade Filter BudgetTransfer Aspect.Mesh
universe u v w
variable {δ ε ρ x : ℝ} {a b c m k : ℕ}

def Design.built (d : Design a b c) : Built a b c := ⟨d.run,d.checked.1⟩

noncomputable def IntegerSource.total (s : IntegerSource) (z : Offer a b c) :=
  s.searchFee a b c + z.last.built.record z.script.emit.P.work +
    z.middle.built.record z.last.run.P.work

def IntegerSource.writeRanked (s : IntegerSource) (a b c : ℕ) :=
  (s.ranked a b c).map fun z => z.middle.run.tape

theorem IntegerSource.restore {s : IntegerSource} {z : Offer a b c}
    (found : s.ranked a b c = some z) :
    s.writeRanked a b c = some z.middle.run.tape ∧
      Tape.read z.middle.run.tape = some (machine z.middle.run.P) ∧
      z.middle.run.tape.length < 2^z.middle.run.bits ∧
      ∀ j ∈ z.middle.run.tape, j < 2^z.middle.run.bits :=
  ⟨by rw [writeRanked,found];rfl,z.middle.run.loaded,z.middle.run.fits_bits⟩

theorem price_stage {d : ℕ} (p : Built a b c) (ha : 0<a) (hb : 0<b) (hc : 0<c)
    (base : 2 ≤ m) (pm : 1 + p.P.work ≤ m^2) (dm : 1+d ≤ m^2) :
    p.record d ≤ m^34 := by
  let v := 1 + max d p.P.work
  have lim : v ≤ m^2 := by unfold v;omega
  have h := p.toNamed.polynomial (D:=1) (G:=64) (s:=v) (k:=4)
    ((p.small ha hb hc).trans (by unfold v;omega)) (by unfold v;omega) le_rfl le_rfl
  have cap : Named.price 1 64 ≤ m^20 :=
    (show Named.price 1 64 ≤ 2^20 by decide).trans (Nat.pow_le_pow_left base 20)
  refine h.trans ((Nat.mul_le_mul cap (Nat.pow_le_pow_left lim 7)).trans ?_)
  rw [←pow_mul,←pow_add]

theorem IntegerSource.paid {s : IntegerSource} {z : Offer a b c}
    (ha : 0<a) (hb : 0<b) (hc : 0<c)
    (sm : 1+2*m ≤ a*c) (ok : z.Good m) (fee : s.searchFee a b c ≤ (a*c+2)^k) :
    s.total z ≤ (a*c+2)^(k+36) := by
  have easy {t : ℕ} (h : t ≤ (1+2*m)*(a*c)) : 1+t ≤ (a*c+2)^2 := by
    have := h.trans (Nat.mul_le_mul_right _ sm)
    nlinarith
  have prev := easy (ok.2.2.trans (Nat.mul_le_mul_right _ (by omega : m ≤ 1+2*m)))
  have last : 1+z.last.run.P.work ≤ (a*c+2)^2 := by
    refine (Nat.add_le_add_left z.last.checked.2 1).trans ?_
    rw [Offer.last,Design.last_cost]
    exact prev
  have next := easy (z.counts ok).2.2
  have x₁ := price_stage z.last.built ha hc hb (by omega : 2 ≤ a*c+2) last prev
  have x₂ := price_stage z.middle.built ha hb hc (by omega : 2 ≤ a*c+2) next last
  let B := a*c+2
  have big : 3 ≤ B := by unfold B;omega
  have pos : 0<B := by omega
  have bound := Nat.add_le_add (Nat.add_le_add fee x₁) x₂
  have c₁ := Nat.pow_le_pow_right pos (by omega : k ≤ k+35)
  have c₂ := Nat.pow_le_pow_right pos (by omega : 34 ≤ k+35)
  have c₃ := Nat.mul_le_mul_left (B^(k+35)) big
  rw [←pow_succ] at c₃
  refine bound.trans ?_
  change B^k + B^34 + B^34 ≤ B^(k+36)
  exact le_trans (by omega : B^k+B^34+B^34 ≤ B^(k+35)*3) c₃

end ThinMatmul.WordRAM
