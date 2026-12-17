import GradeMeterRoots
import PrintTiming

/-! The grade in a reader window only sees the auxiliary slot in
each factor. Its distribution is unchanged by the varying matrices. -/
set_option autoImplicit false
set_option maxHeartbeats 850000
set_option maxRecDepth 5200
namespace ThinMatmul.IntegralAlgebra.Initial.Replay.GradeMeter
open SpareCopies GradedMoments Layer WindowShear
open private copies from GradeMeter
variable {F : Type} [Lean.Grind.CommRing F] {P : ℕ}

theorem windowBias (a : Root F P)
    (h p : ℕ) (r : F) (dir : Bool) (z : Slots h a.factor.idx) :
    (Full.digit (fieldBias : Bias ℚ) (a.axis h p r dir)).bit.p =
      (hits h p dir : ℚ)/↑(h+1) := by
  let c := a.axis h p r dir
  let d := Full.digit (fieldBias : Bias ℚ) c
  have letters : d.letters = (((Schedule.fin (h+1)).pair a.schedule).entries.map
      fun x => flag h p dir x.1.val) := by cases dir <;> rfl
  have len : d.letters.length = (h+1)*a.schedule.size := by
    rw [letters,List.length_map]
    exact (Schedule.size_pair ..).trans (by rw [Schedule.size_fin])
  have ct : d.letters.countP id = hits h p dir * a.schedule.size := by
    rw [letters]
    exact copies (List.finRange (h+1)) a.schedule.entries (fun i => flag h p dir i.val)
  have pos : 0 < a.schedule.size := List.length_pos_of_mem (a.schedule.covers z.2)
  have eq : (d.letters.length:ℚ) * d.bit.p = (d.letters.countP id:ℚ) := d.balance
  rw [len,ct,Nat.cast_mul,Nat.cast_mul] at eq
  apply (eq_div_iff (by positivity : (↑(h+1):ℚ) ≠ 0)).2
  apply mul_right_cancel₀ (by positivity : (a.schedule.size:ℚ) ≠ 0)
  exact (show d.bit.p * (↑(h+1):ℚ) * ↑a.schedule.size =
    ↑(h+1)*↑a.schedule.size*d.bit.p by ring).trans eq

theorem windowGrade (h p : ℕ) (dir : Bool)
    (l : List (Root F P)) (z : Cells (h+1) l) :
    (WindowShear.shear (fieldBias : Bias ℚ) h p 1 dir l).grade z =
      (fraction h p dir (address h (factors l) z)).read := by
  induction l with
  | nil => rw [show address h (factors ([] : List (Root F P))) z = [] from rfl]
           simp [WindowShear.shear,Full.unit,read_eq]
  | cons a l ih =>
    rw [show address h (factors (a::l)) z = z.1.1.val :: address h (factors l) z.2 from rfl]
    simp only [WindowShear.shear,Full.product,Full.combined,ih,values,
      windowBias _ _ _ _ _ z.1, read_eq,List.countP_cons,List.length_cons]
    have hsrc : (a.axis h p 1 dir).source z.1 =
        flag h p dir z.1.1.val := by cases dir <;> rfl
    rw [hsrc]
    cases flag h p dir z.1.1.val <;> simp <;> ring

end ThinMatmul.IntegralAlgebra.Initial.Replay.GradeMeter
