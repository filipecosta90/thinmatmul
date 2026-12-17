import TiltLedger
import GuardedSearch

/-! Only the outermost level changes its proportions.
Use a reader for that level and an unchanged two-level tail. -/
set_option autoImplicit false
set_option maxHeartbeats 1300000
set_option maxRecDepth 6500
namespace ThinMatmul.Cascade.Compile.Guarded.First
open BudgetTransfer ShortListScale Real
variable {A D ρ x y : ℝ} {M q n u v L m a b h w d : ℕ} {F : Formula}

abbrev Lookup (n M L : ℕ) (ρ A : ℝ) := ∀ q, Φ n ≤ q → Tilting n q M L ρ A

def attach (p : Output h w d) (r : Tilting n q M L ρ A)
    (a b u v : ℕ)
    (good : q ≤ u*v ∧ 0<u ∧ 0<v ∧ 0<h ∧ 0<w ∧
      a ≤ h*r.F.x*u ∧ b ≤ w*r.F.y*v) : Output a b (d+1) :=
  let B := r.batch u v good.1
  let hk := r.valid.fits.nonempty
  ⟨p.k*r.F.k,Nat.mul_pos p.pos hk,
    .stage p.plan r.F.list B.val r.valid.valid B.property.1 B.property.2.1 B.property.2.2.1
      r.valid.fits.copies (hk.trans_le (le_min_iff.mp r.valid.fits.fits).1) hk
      good.2.1 good.2.2.1 good.2.2.2.2.2.1 good.2.2.2.2.2.2
      good.2.2.2.1 good.2.2.2.2.1 p.pos⟩


def run (get : Lookup n M L ρ A) (t : Runtime d) : Runtime (d+1) :=
  fun a b xs => match xs with
  | [] => none
  | (q,u,v,h,w)::rest =>
    if large : Φ n ≤ q then
      let r := get q large
      if good : q ≤ u*v ∧ 0<u ∧ 0<v ∧ 0<h ∧ 0<w ∧ a ≤ h*r.F.x*u ∧ b ≤ w*r.F.y*v then
        (t h w rest).map (fun p => attach p r a b u v good)
      else none
    else none

theorem hit (get : Lookup n M L ρ A) (t : Runtime d)
    (large : Φ n ≤ q) (p : Output h w d) (rest : List Entry) (eq : t h w rest = some p)
    (good : q ≤ u*v ∧ 0<u ∧ 0<v ∧ 0<h ∧ 0<w ∧
      a ≤ h*(get q large).F.x*u ∧ b ≤ w*(get q large).F.y*v) :
    run get t a b ((q,u,v,h,w)::rest) =
      some (attach p (get q large) a b u v good) := by
  simp only [run,dite_eq_left large,dite_eq_left good,eq,Option.map_some]

theorem bounds (ha : 1 ≤ A) (f : IntegralFamily n q M L ρ A F)
    (z : Fill F n q M (panelExponent A) D ρ x y u v)
    (hm : rows ρ x * cols ρ x ≤ m) :
    (q,u,v,rows ρ y,cols ρ y) ∈ Compile.choices (2*m) ∧ rows ρ y * cols ρ y ≤ 2*m := by
  obtain ⟨_,pu,pv⟩ := room_for_arrays ha z.arrays
  have hr : 0 < rows ρ y := side_pos _ _
  have hc : 0 < cols ρ y := side_pos _ _
  have px := f.fits.nonempty.trans_le (le_min_iff.mp f.fits.fits).1
  have py := f.fits.nonempty.trans_le (le_min_iff.mp f.fits.fits).2
  have vs : vol x ≤ (m:ℝ) := (vol_le ρ x).trans (by
    rw [← Nat.cast_mul]
    exact Nat.cast_le.mpr hm)
  have cap : rows ρ y * cols ρ y * (F.x*F.y)*(u*v) ≤ 2*m := by
    have sm : 1 + (2:ℝ)^(-(q:ℝ)) ≤ 2 := by
      have a := Real.rpow_le_one_of_one_le_of_nonpos (by norm_num : (1:ℝ) ≤ 2)
        (neg_nonpos.mpr (Nat.cast_nonneg (α:=ℝ) q))
      linarith
    have h := z.pad.trans (mul_le_mul vs sm (by positivity) (by positivity))
    rw [mul_comm (m:ℝ) 2] at h
    unfold rows cols
    exact_mod_cast h
  have uv := (Nat.le_mul_of_pos_left _ (Nat.mul_pos (Nat.mul_pos hr hc) (Nat.mul_pos px py))).trans cap
  have sides := (Nat.le_mul_of_pos_right _ (Nat.mul_pos px py)).trans
    ((Nat.le_mul_of_pos_right _ (Nat.mul_pos pu pv)).trans cap)
  have l := (Nat.le_mul_of_pos_right _ pv).trans uv
  have r := (Nat.le_mul_of_pos_left _ pu).trans uv
  have b : 2^q ≤ u := (Nat.pow_le_pow_right (by decide) (Nat.le_mul_of_pos_left q
    (panel_positive ha))).trans (le_min_iff.mp z.arrays).1
  exact ⟨choices_mem (b.trans l) l r ((Nat.le_mul_of_pos_right _ hc).trans sides)
    ((Nat.le_mul_of_pos_left _ hr).trans sides),sides⟩

end ThinMatmul.Cascade.Compile.Guarded.First
