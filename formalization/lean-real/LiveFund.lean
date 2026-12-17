import Adaptive
import LiveFrames
import RouteCompiled
import RoutePlain

/-! Fund the integer crop directly at each node. A small fraction
of the current dot may disappear even when the passive axes are
chosen adaptively. The common fund covers all remaining branch choices. -/
namespace ThinMatmul.LiveCap
open Population (ell r)
open ThinMatmul.Dyadic (level Pair)
open PackedBranch (Job Shapes Dots Plan Layout Pooled returned inputs outputs events events_spec)
open PackedBranch.Parallel (Flow Relabel Frame Method)
open IntegralAlgebra (K)
open IntegralAlgebra.VectorBranch
open Adaptive (cfg)
noncomputable section
variable {m n d s : ℕ} {hm : 0 < m} {jobs : List Job} {F G : Shapes s}
  {V W D : Dots} {q : Plan s jobs F G} {z : Adaptive} {j : Job}

def reserve (n s : ℕ) := n^(74+98*s)

/-- Both the extra room for future remainders and the prescribed
return fit the current dot after allowing one loss per remaining job. -/
def Fund (n s : ℕ) (jobs : List Job) (V W : Dots) : Prop :=
  ∀ i, n^70 * (reserve n s * inputs jobs i) ≤ (n^70-jobs.length) * V i ∧
    n^70 * (W i * inputs jobs i) ≤ (n^70-jobs.length) * V i * outputs jobs i

theorem Fund.lower (h : Fund n s jobs V W) (hn : 0 < n) (i : Fin 3) :
    reserve n s ≤ V i := by
  have p : 0 < inputs jobs i := by
    rw [← (events_spec jobs i).2.2.1]
    exact (PackedPool.positive (events_spec jobs i).1).1
  exact (Nat.le_mul_of_pos_right _ p).trans (Nat.le_of_mul_le_mul_left
    ((h i).1.trans (Nat.mul_le_mul_right _ (Nat.sub_le ..))) (Nat.pow_pos hn))

theorem Fund.done (h : Fund n s [] V W) (hn : 0 < n) : PackedBranch.Fits W V := by
  intro i
  have e := (h i).2
  simp only [inputs,outputs,List.map_nil,List.prod_nil,List.length_nil,
    Nat.sub_zero,Nat.mul_one] at e
  exact Nat.le_of_mul_le_mul_left e (Nat.pow_pos hn)

private theorem consume {R k V D a b X Y Z : ℕ}
    (hr : 0 < R) (ha : 0 < a)
    (before : R*(X*(a*Y)) ≤ (R-(k+1))*V*(b*Z))
    (out : (R-1)*(V*b) ≤ R*(D*a)) :
    R*(X*Y) ≤ (R-k)*D*Z := by
  have le : R*(R-(k+1)) ≤ (R-k)*(R-1) := by
    rw [show R-(k+1) = R-k-1 by omega,Nat.mul_sub,Nat.mul_one,
      Nat.mul_comm (R-k),Nat.sub_mul,Nat.one_mul]
    omega
  apply Nat.le_of_mul_le_mul_left _ (Nat.mul_pos hr ha)
  calc
    R*a*(R*(X*Y)) = R*(R*(X*(a*Y))) := by ac_rfl
    _ ≤ R*((R-(k+1))*V*(b*Z)) := Nat.mul_le_mul_left _ before
    _ = (R*(R-(k+1)))*(V*b)*Z := by ac_rfl
    _ ≤ (R-k)*(R-1)*(V*b)*Z := Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ le)
    _ = (R-k)*((R-1)*(V*b))*Z := by ac_rfl
    _ ≤ (R-k)*(R*(D*a))*Z := Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ out)
    _ = R*a*((R-k)*D*Z) := by ac_rfl

def Pays (n : ℕ) (j : Job) (V D : Dots) :=
  ∀ i, (n^70-1)*(V i*j.after i) ≤ n^70*(D i*j.before i)

theorem Fund.step (h : Fund n s (j::jobs) V W) (hn : 0 < n)
    (out : Pays n j V D) : Fund n s jobs D W := by
  intro i
  obtain ⟨a,b⟩ := PackedPool.positive (j.events_spec i).1
  rw [(j.events_spec i).2.2.1] at a
  rw [(j.events_spec i).2.2.2] at b
  refine ⟨?_,consume (Nat.pow_pos hn) a (h i).2 (out i)⟩
  have step := consume (k:=jobs.length) (X:=reserve n s) (Y:=inputs jobs i) (Z:=1)
    (b:=1) (D:=D i) (V:=V i) (show 0 < n^70 from Nat.pow_pos hn) a
    (by rw [Nat.mul_one]; exact (h i).1)
    ((Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ (show 1 ≤ j.after i from b))).trans (out i))
  rwa [Nat.mul_one] at step

end
end ThinMatmul.LiveCap
