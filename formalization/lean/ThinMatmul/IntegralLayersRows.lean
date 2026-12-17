import ThinMatmul.IntegralLayersTotal

/-!
# Joining paths with different local clearing exponents

One step can apply a factor on some rows and idle on others.
At each output slot a shorter path is represented by none.
Each active row may have a smaller denominator exponent than the
common bound. Raising its exponent leaves all raw weights unchanged.
-/
namespace ThinMatmul.IntegralLayers
open Lean.Grind Layer
universe u v
variable {R : Type u} {K : Type v} [CommRing R] [CommRing K]
    {h : Copies.Hom R K} {L : R} {P m : Nat} {S : Type}

structure LocalRow (h : Copies.Hom R K) (L : R) (S : Type) (P m : Nat) where
  n : Nat
  small : n ≤ m
  row : Row (Coeff h L n) S P

namespace LocalRow
variable (f : LocalRow h L S P m)

def common : Row (Coeff h L m) S P := coeffs (fun c => c.raise f.small) f.row

theorem raw : coeffs Coeff.raw f.common = coeffs Coeff.raw f.row := by
  simp only [common,coeffs,List.map_map,Function.comp_def,Coeff.raise]

theorem scaled (x : S → R) :
    (coeffs Coeff.cleared f.common).eval x =
    L^(m-f.n) * (coeffs Coeff.cleared f.row).eval x := by
  simp only [Row.eval,common,coeffs,List.map_map,Function.comp_def,Coeff.raise,Row.read]
  rw [Semiring.left_distrib,Semiring.mul_assoc]
  apply congrArg (L ^ (m - f.n) * (f.row.main.2.cleared * x f.row.main.1) + ·)
  simp only [GradedExpansion.Plan.sumOn,List.map_map,Function.comp_def,Row.read]
  induction f.row.extra with
  | nil => simp [Semiring.mul_zero]
  | cons a l ih =>
    rw [List.map_cons,List.map_cons,List.sum_cons,List.sum_cons,ih,Semiring.left_distrib]
    grind

def active (f : Row (Coeff h L m) S P) : LocalRow h L S P m :=
  ⟨m,Nat.le_refl _,f⟩

def integral (h : Copies.Hom R K) (L : R) (m : Nat) (r : Row R S P) :
    LocalRow h L S P m :=
  ⟨0,Nat.zero_le _,coeffs (Coeff.integral h L 0) r⟩

end LocalRow

def synchronize (rows : S → Option (LocalRow h L S P m)) : Factor h L S P :=
  ⟨m,fun s => (rows s).elim (Row.single s (Coeff.idle h L m)) LocalRow.common⟩

theorem synchronize_idle (rows : S → Option (LocalRow h L S P m)) (s : S)
    (idle : rows s = none) (x : S → R) (v : S → K) :
    applyStep (synchronize rows).raw v s = v s ∧
    applyStep (synchronize rows).cleared x s = L^m * x s := by
  simp only [applyStep,Factor.raw,Factor.cleared,synchronize,idle,Option.elim_none]
  exact ⟨congrFun (Factor.idle_raw (h := h) (L := L) (m := m) (P := P) v) s,
    congrFun (Factor.idle_cleared (h := h) (L := L) (m := m) (P := P) x) s⟩

theorem synchronize_active (rows : S → Option (LocalRow h L S P m)) (s : S)
    (f : LocalRow h L S P m) (live : rows s = some f) (x : S → R) :
    (synchronize rows).raw s = coeffs Coeff.raw f.row ∧
    applyStep (synchronize rows).cleared x s =
      L^(m-f.n) * (coeffs Coeff.cleared f.row).eval x := by
  simp only [applyStep,Factor.raw,Factor.cleared,synchronize,live,Option.elim_some]
  exact ⟨f.raw,f.scaled x⟩

end ThinMatmul.IntegralLayers
