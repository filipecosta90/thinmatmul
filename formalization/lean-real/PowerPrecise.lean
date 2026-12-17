import PowerComb
import PowerHeight
namespace ThinMatmul.BudgetTransfer.Flat
open ShortListScale WindowPower RationalStop.Integer
open Cascade.Compile (Poly)
variable {n q d C t k I x y N D m : ℕ} {S : Type}

def precision (C D N : ℕ) :=
  let w := N^(D+(D+D)+4*C+1)
  (N^C+2*N+1)*((w+1)*N*(C*N+1)*N^2)

def widthBound (C D N : ℕ) :=
  scoreBits (precision C D N) (N^(D+(D+D)+4*C+1)) (C*N) N

def testFee (C D N : ℕ) :=
  testsCap C D N * ((N+1)+(widthBound C D N)^2)

theorem testFee_poly (C D : ℕ) : Poly (testFee C D) := by
  have h := Poly.linear
  have o := Poly.constant 1
  have e := (Poly.constant C).mul h
  have w := h.power (D+(D+D)+4*C+1)
  have p : Poly (precision C D) :=
    (((h.power C).add ((Poly.constant 2).mul h)).add o).mul
      ((((w.add o).mul h).mul (e.add o)).mul (h.power 2))
  have a := (w.add o).add (p.add ((p.mul w).add p))
  have b : Poly (widthBound C D) :=
    ((e.add (a.add o)).add (Poly.constant 2)).add ((h.add o).add o)
  exact (testsCap_poly C D).mul ((h.add o).add (b.power 2))

theorem tau_le (bs : List (Band S ℝ)) (b : Band S ℝ) (h : b ∈ bs) :
    b.τ ≤ WindowPower.budget bs := by
  induction bs with
  | nil => contradiction
  | cons a l ih =>
    rw [WindowPower.budget,List.map_cons,List.sum_cons]
    rcases List.mem_cons.mp h with rfl|h
    · exact Nat.le_add_right _ _
    exact (ih h).trans (Nat.le_add_left ..)

theorem Data.tau_bound (a : Data I x y k m) (v : a.Valid n d C)
    (b : Band (Fin a.s) ℚ) (h : b ∈ a.bs) : b.τ ≤ C*n :=
  (tau_le a.bands (RationalStop.real b) (List.mem_map_of_mem h)).trans
    ((Nat.le_mul_of_pos_right _ (Population.ell_pos n)).trans v.weight)

end ThinMatmul.BudgetTransfer.Flat
