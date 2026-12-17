import StraightProduct

namespace ThinMatmul.Straight.Bilinear
variable {a b c n : Nat}

/-- Keep equality on the product wires available for the next factor. -/
structure Executable (a b c : Nat) where
  program : MM a b c
  eq : DecidableEq program.W

def singleton : MM 1 1 1 :=
  let t : Add (Grid 1 1) (Grid 1 1) := ⟨[],fun i => some (.inl i)⟩
  package (FiniteFormula.grid 1 1) FiniteFormula.grid_nd t t t

theorem singleton_correct : singleton.Correct := by
  intro x y o
  have a : o.1 = 0 := Fin.ext (by omega)
  have b : o.2 = 0 := Fin.ext (by omega)
  have h : List.finRange 1 = [0] := by decide
  rw [h]
  change x (o.1,o.2) * y (o.1,o.2) = _
  simp [a,b]

def repeated (P : MM a b c) [eq : DecidableEq P.W] (ha : 0 < a) (hc : 0 < c) :
    (t : Nat) → Executable (a^t) (b^t) (c^t)
  | 0 => ⟨singleton,inferInstanceAs (DecidableEq (Grid 1 1))⟩
  | t+1 =>
    let V := repeated P ha hc t
    letI := V.eq
    ⟨V.program.tensorCode P ha hc,inferInstanceAs (DecidableEq (V.program.W × P.W))⟩

def powerCode (P : MM a b c) [DecidableEq P.W] (ha : 0 < a) (hc : 0 < c) (t : Nat) :
    MM (a^t) (b^t) (c^t) := (P.repeated ha hc t).program

theorem powerCode_spec (P : MM a b c) [DecidableEq P.W] (ok : P.Correct)
    (ha : 0 < a) (hc : 0 < c)
    (hx : a*b ≤ n) (hy : b*c ≤ n) (hz : a*c ≤ n) (hw : P.work ≤ n) (t : Nat) :
    let Q := P.powerCode ha hc t
    Q.Correct ∧ Q.products = P.products^t ∧ Q.work ≤ n^t := by
  induction t with
  | zero => exact ⟨singleton_correct,rfl,Nat.le_refl 1⟩
  | succ t ih =>
    let V := P.repeated ha hc t
    let Q := V.program
    letI : DecidableEq Q.W := V.eq
    obtain ⟨h,r,w⟩ := ih
    change Q.Correct at h
    change Q.products = _ at r
    change Q.work ≤ _ at w
    have m := Q.tensorCode_spec P h ok ha hc
    refine ⟨m.1,m.2.1.trans (by rw [r,Nat.pow_succ]),Nat.le_trans (Nat.le_of_eq m.2.2) ?_⟩
    calc
      _ ≤ n*Q.x.gates.length + n*Q.y.gates.length + n*Q.z.gates.length + Q.products*n :=
        Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_right _ hx)
          (Nat.mul_le_mul_right _ hy)) (Nat.mul_le_mul_right _ hz)) (Nat.mul_le_mul_left _ hw)
      _ = Q.work*n := by simp only [work,Nat.right_distrib];ac_rfl
      _ ≤ n^t*n := Nat.mul_le_mul_right _ w

end ThinMatmul.Straight.Bilinear
