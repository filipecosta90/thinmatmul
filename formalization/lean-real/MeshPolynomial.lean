import MeshBilling

/-! The initial direct program, failed and successful parses, and
every candidate comparison fit one polynomial in the input sizes. -/
set_option exponentiation.threshold 1024
set_option autoImplicit false
set_option maxHeartbeats 1400000
set_option maxRecDepth 5300
set_option cleanup.letToHave false
namespace ThinMatmul.Aspect.Mesh
open Scale
open Splits.Mesh (Guard makeSize emit)
open ShortListScale (Φ)
open Population (r ell)
open SingleRun (loan)
open ThinMatmul.Shape (gain)
variable {a b c n d i j k M B : ℕ} {s : Size}
open Splits.Mesh (accept accept_iff)
attribute [local csimp] Engine.amount_eq Engine.stretch_eq

def degree (P : ParserCharge) (T : Tariff) :=
  270+(P.degree+24+1)+menuDegree T+1+visitDegree T.degree+1

theorem dimensions_fit (ha : 0<a) (hb : 0<b) (hc : 0<c) :
    a ≤ cutoff a b c ∧ b ≤ cutoff a b c ∧ c ≤ cutoff a b c := by
  have e := Nat.le_mul_of_pos_right (a*c) hb
  have f := Nat.le_mul_of_pos_left b (Nat.mul_pos ha hc)
  have g := Nat.le_mul_of_pos_right a hc
  have h := Nat.le_mul_of_pos_left c ha
  unfold cutoff
  omega

theorem charge_bound (P : ParserCharge) (T : Tariff) (ha : 0<a) (hb : 0<b) (hc : 0<c) :
    charge P T a b c ≤ (cutoff a b c+2)^degree P T := by
  obtain ⟨v,w,x⟩ := dimensions_fit ha hb hc
  have e : ∀ j ∈ (Script.direct (C:=150001) (ad:=@Issued) a b c).args, j ≤ cutoff a b c := by
    simp only [Script.args,List.forall_mem_cons]
    exact ⟨v,w,x,by simp⟩
  exact combine_cost (combine_cost (check_total P v w x) (menu_total T a b c))
    (Script.visits_eleven T (.direct a b c) e (by change 1 ≤ 11;decide))

theorem outer_bound (a b c : ℕ) : cutoff a b c+2 ≤ (a*c+b+2)^2 := by
  unfold cutoff
  nlinarith [sq_nonneg (a*c),sq_nonneg b]

def power (P : ParserCharge) (T : Tariff) := 2*degree P T

theorem affordable (P : ParserCharge) (T : Tariff) (ha : 0<a) (hb : 0<b) (hc : 0<c) :
    charge P T a b c ≤ (a*c+b+2)^power P T := by
  rw [power,pow_mul]
  exact (charge_bound P T ha hb hc).trans (Nat.pow_le_pow_left (outer_bound ..) _)

end ThinMatmul.Aspect.Mesh
