import GroupRefreshRaw
import BorderPairLaw
import GlobalBorderCopies
set_option autoImplicit false
set_option maxHeartbeats 1250000
noncomputable section
namespace ThinMatmul.Border.Paired
open Real Global Tail
variable {n F H B r I q J : ℕ} {τ δ : ℝ} {L U : Gains} {jobs a : Jobs} {g gs : Chunks}
variable {t : Dyad.Track (Tail.moves a).length} {V : Box}

def Space (F H B : ℕ) (g : Chunks) (V : Box) :=
  ∀ i, 0 < V i ∧ 2*logb 2 H + drift F g.length ≤ logb 2 (V i) ∧
    logb 2 (V i) + drift F g.length + 4*spent g ≤ B

theorem scale_nonneg (hc : 4 ≤ F) : 0 ≤ logb 2 F :=
  logb_nonneg (by norm_num) (by exact_mod_cast (show 1 ≤ F by omega))

namespace Setup
variable (s : Setup n F H B r I q τ δ L U jobs g)
include s

theorem start (sizes : Sizes V L U) (bound : g.length ≤ q) : Space F H B g V := by
  have e := mul_le_mul_of_nonneg_right (Nat.cast_le.mpr bound)
    (show 0 ≤ logb 2 F + 7 by linarith [scale_nonneg s.fine])
  change drift F g.length ≤ drift F q at e
  intro i
  refine ⟨(sizes i).1,?_,?_⟩
  · linarith only [e,(sizes i).2.1,s.cover i]
  linarith only [e,(sizes i).2.2,s.limit i]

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

theorem guard (sub : (a,J) ∈ g) (unit : UnitLaw r J a t)
    (paid : Space F H B gs V) (o : Fin 3) (b)
    (used : b ∈ (t.run o).selected (keep J)) :
    (t.run o).Guard V b F H ((2:ℝ)^(4*J*(1+toll r))) := by
  have cap := s.cap
  refine ⟨(List.mem_filter.mp used).1,s.fine,by positivity,?_,
    s.room _ sub,s.active paid,?_,?_⟩
  · intro k hk
    exact (unit.valid.step k hk).cap.trans (by omega)
  · intro i
    have e := unit.values o b used i
    exact Dyad.factor_floor e.2.2.1 e.2.2.2.1
  intro i z hz
  exact Dyad.factor_floor ((t.run o).growth_pos z i)
    ((unit.values o b used i).2.2.2.2 z hz)

theorem costs (sub : (a,J) ∈ g) (unit : UnitLaw r J a t) (paid : Space F H B ((a,J)::gs) V)
    (o : Fin 3) (b) (used : b ∈ (t.run o).selected (keep J)) (i : Fin 3) :
    0 < Grid.rounded F ((t.run o).deliver V (repeated H) (Grid.span F H) b i) ∧
    2*logb 2 H + drift F gs.length ≤
      logb 2 (Grid.rounded F ((t.run o).deliver V (repeated H) (Grid.span F H) b i)) ∧
    logb 2 (Grid.rounded F ((t.run o).deliver V (repeated H) (Grid.span F H) b i)) +
      drift F gs.length + 4*spent gs ≤ B := by
  have c := s.guard sub unit paid o b used
  have big := Grid.span_pos s.fine s.height
  have d := c.rounded _ big
  have l := d.increment (Grid.range s.fine).2 big (fun j => (paid j).1) i
  simp only [repeated] at l
  rw [Grid.debit_eq s.fine s.height s.divide] at l
  have p := lt_of_lt_of_le (Nat.cast_pos.mp c.scale_pos) (c.delivery _ big i)
  refine ⟨Nat.cast_pos.mp (lt_of_lt_of_le
    (mul_pos (sub_pos.mpr c.controlled.small) (Nat.cast_pos.mpr p)) (d.out i)),?_⟩
  obtain ⟨x,y⟩ := abs_le.mp l
  have need := paid i
  have eq : spent ((a,J)::gs) = J+spent gs := by simp [spent]
  have e : drift F (((a,J)::gs).length) = drift F gs.length + logb 2 F + 7 := by
    simp only [drift,List.length_cons,Nat.cast_add,Nat.cast_one];ring
  rw [eq,e,Nat.cast_add] at need
  have r₁ := unit.values o b used i
  have bound := (Grid.range s.fine).2
  have nz := scale_nonneg s.fine
  unfold Grid.debit at x y
  split at x <;> split at y <;> constructor <;>
    linarith only [r₁.1,r₁.2.1,x,y,bound,need.2.1,need.2.2,nz]

theorem deliver (sub : (a,J) ∈ g) (unit : UnitLaw r J a t)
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
  refine le_trans ((s.guard sub unit paid o b used).raw_cap s.divide i) ?_
  linarith only [need,nonneg,Nat.cast_nonneg (α:=ℝ) (spent gs),(unit.values o b used i).2.1]
end Setup
end ThinMatmul.Border.Paired
