import StraightBasic
namespace ThinMatmul.Straight
open Transpose (basis)
open scoped Classical

theorem positive {a b c : Nat} (P : MM a b c) (ok : P.Correct)
    (ha : 0<a) (hb : 0<b) (hc : 0<c) : 0 < P.products := by
  apply Classical.byContradiction
  intro h
  have he : P.wires.entries = [] := List.eq_nil_of_length_eq_zero
    (Nat.eq_zero_of_not_pos h)
  let i : Grid a b := (⟨0,ha⟩,⟨0,hb⟩)
  let j : Grid b c := (⟨0,hb⟩,⟨0,hc⟩)
  have e : P.calcZ (basis i) (basis j) (i.1,j.2) = 1 :=
    (ok _ _ _).trans ((prodAt_basis i j (i.1,j.2)).trans (ite_eq_left ⟨rfl,rfl,rfl⟩))
  rw [Bilinear.calcZ,P.z.matrix P.wires P.nd,he] at e
  exact absurd (show (0:Int) = 1 from e) (by decide)

theorem vector (a b : Nat) :
    ∃ P : MM a b 1, P.Correct ∧ P.products = a*b ∧ P.work ≤ 10*(a*b) := by
  obtain ⟨P,ok,e,h⟩ := direct a b 1
  rw [Nat.mul_one] at e h
  exact ⟨P,ok,e,by omega⟩

end ThinMatmul.Straight
