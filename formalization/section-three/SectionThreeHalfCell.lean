import SectionThreeHalfTracks

/-! A local grid certificate for one group of variable length. -/
set_option autoImplicit false
set_option maxHeartbeats 1500000
noncomputable section
namespace ThinMatmul.Border.Grow.Half
open Real Paired
variable {F H B r I q J : ℕ} {τ ε : ℝ} {a : Tail.Jobs} {gs : Chunks}
variable {t : Dyad.Track (Tail.moves a).length} {V : Box}

structure Cell (F H B r I q : ℕ) (τ ε : ℝ) (a : Tail.Jobs) (J : ℕ) : Prop where
  fine : 4 ≤ F
  divide : F ∣ H
  cap : 2*r + 2 ≤ H
  tau : 0 ≤ τ
  small : τ ≤ 1
  positive : 0 ≤ ε
  quantity : F*Grid.capacity F H ≤ I*survival F τ ^ q
  room : 2*(((Tail.moves a).length:ℝ)+1)*F*
    (2:ℝ)^(4*J*(1+logb 2 (2*r+2:ℝ))) ≤ H
  rate : (2:ℝ)^(-(J:ℝ))+3*((F:ℝ)*B+1)^3*τ ≤ ε

namespace Cell
theorem height (a : Cell F H B r I q τ ε a J) : F ≤ H :=
  Nat.le_of_dvd (by have := a.cap; omega) a.divide

theorem copies (a : Cell F H B r I q τ ε a J)
    {t : ℕ} (dt : t ≤ q) {N : ℕ} (cost : (I:ℝ)*survival F τ^t ≤ N) :
    Grid.room F H N := by
  obtain ⟨lo,hi⟩ := Grid.range a.fine
  have hF : 1 ≤ (F:ℝ) := by exact_mod_cast (show 1 ≤ F by have := a.fine;omega)
  have l : 0 ≤ 1-Grid.loss F := by linarith
  have pos := a.tau
  have p : 0 ≤ survival F τ := by unfold survival;positivity
  have u : survival F τ ≤ 1 := by
    unfold survival
    apply (div_le_one (by positivity)).mpr
    have p₁ : (1-Grid.loss F)^7 ≤ 1 := pow_le_one₀ l (by linarith)
    exact (mul_le_mul p₁ a.small pos zero_le_one).trans (by rw [one_mul];exact one_le_pow₀ hF)
  have e := a.quantity.trans ((mul_le_mul_of_nonneg_left
    (pow_le_pow_of_le_one p u dt) (Nat.cast_nonneg I)).trans cost)
  unfold Grid.room
  exact_mod_cast e

variable (s : Cell F H B r I q τ ε a J)
include s
theorem active (paid : Space F H B gs V) (i : Fin 3) : H^2 ≤ V i := by
  have nn : 0 ≤ drift F gs.length :=
    mul_nonneg (Nat.cast_nonneg _) (by linarith [scale_nonneg s.fine])
  have hp : 0 < H := by have := s.cap;omega
  have e : logb 2 ((H:ℝ)^2) ≤ logb 2 (V i) := by
    rw [logb_pow]
    push_cast
    linarith only [nn,(paid i).2.1]
  have k := rpow_le_rpow_of_exponent_le (by norm_num : (1:ℝ) ≤ 2) e
  rw [rpow_logb (by norm_num) (by norm_num) (by positivity),
    rpow_logb (by norm_num) (by norm_num) (Nat.cast_pos.mpr (paid i).1)] at k
  exact_mod_cast k

theorem guard (unit : UnitLaw r J a t)
    (paid : Space F H B gs V) (o : Fin 3) (b)
    (used : b ∈ (t.run o).selected (keep J)) :
    (t.run o).Guard V b F H ((2:ℝ)^(4*J*(1+toll r))) := by
  have cap := s.cap
  refine ⟨(List.mem_filter.mp used).1,s.fine,by positivity,?_,
    s.room,s.active paid,?_,?_⟩
  · intro k hk
    exact (unit.valid.step k hk).cap.trans (by omega)
  · intro i
    have e := unit.values o b used i
    exact Dyad.factor_floor e.2.2.1 e.2.2.2.1
  intro i z hz
  exact Dyad.factor_floor ((t.run o).growth_pos z i)
    ((unit.values o b used i).2.2.2.2 z hz)

theorem deliver (unit : UnitLaw r J a t)
    (paid : Space F H B ((a,J)::gs) V) (o : Fin 3) (b)
    (used : b ∈ (t.run o).selected (keep J)) (i : Fin 3) :
    logb 2 ((t.run o).deliver V (repeated H) (Grid.span F H) b i) ≤ B := by
  have need := (paid i).2.2
  have eq : spent ((a,J)::gs) = J+spent gs := by simp [spent]
  have e : drift F (((a,J)::gs).length) = drift F gs.length + logb 2 F + 7 := by
    simp only [drift,List.length_cons,Nat.cast_add,Nat.cast_one];ring
  rw [eq,e,Nat.cast_add] at need
  have nonneg : 0 ≤ drift F gs.length :=
    mul_nonneg (Nat.cast_nonneg _) (by linarith [scale_nonneg s.fine])
  refine le_trans ((s.guard unit paid o b used).raw_cap s.divide i) ?_
  linarith only [need,nonneg,Nat.cast_nonneg (α:=ℝ) (spent gs),(unit.values o b used i).2.1]

end Cell
end ThinMatmul.Border.Grow.Half
end
