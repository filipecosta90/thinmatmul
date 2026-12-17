import PrintShort
import StartProgram
import InitialHeights

/-! A rational X grade can be generated without querying a matrix
coefficient or inspecting a list of factor values. Its numerator uses
one count of the marked auxiliary positions and one count on the
address itself. All factors have the same denominator h+1. -/
set_option autoImplicit false
set_option maxHeartbeats 800000
set_option maxRecDepth 4800
namespace ThinMatmul.IntegralAlgebra.Initial.Replay.GradeMeter
open SpareCopies GradedMoments Layer
universe u
variable {F : Type u} [Lean.Grind.CommRing F] {P h : ℕ}

def flag (h p : ℕ) (dir : Bool) (i : ℕ) :=
  if dir then decide (0 < i ∧ (i-1)%2 = p) else decide (i < h ∧ i%2 = p)

def hits (h p : ℕ) (dir : Bool) :=
  (List.finRange (h+1)).countP (fun i => flag h p dir i.val)

theorem hits_le (p : ℕ) (dir : Bool) : hits h p dir ≤ h+1 :=
  List.countP_le_length.trans_eq List.length_finRange

private theorem copies {I J : Type} (l : List I) (r : List J) (f : I → Bool) :
    (((l.flatMap fun i => r.map fun j => (i,j)).map (fun z => f z.1)).countP id) =
        l.countP f * r.length := by
  have unit (i : I) :
      (((r.map fun j => (i,j)).map (fun z => f z.1)).countP id) =
      if f i then r.length else 0 := by
    induction r with
    | nil => simp
    | cons j r ih => cases q : f i <;> simp [q] at ih ⊢
  induction l with
  | nil => simp
  | cons i l ih =>
    rw [List.flatMap_cons,List.map_append,List.countP_append,unit,ih,List.countP_cons]
    cases q : f i <;> simp [Nat.add_mul,Nat.add_comm]

theorem bias (a : SpareCopies.Factor F) [DecidableEq a.idx] (fit : a.rows.size ≤ P)
    (h p : ℕ) (r : F) (dir : Bool) (z : Slots h a.idx) :
    (Full.digit (fieldBias : Bias ℚ) (channel h p r dir a fit)).bit.p =
      (hits h p dir : ℚ)/↑(h+1) := by
  let c := channel h p r dir a fit
  let d := Full.digit (fieldBias : Bias ℚ) c
  have letters : d.letters = (((Schedule.fin (h+1)).pair a.rows).entries.map
      fun x => flag h p dir x.1.val) := by cases dir <;> rfl
  have len : d.letters.length = (h+1)*a.rows.size := by
    rw [letters,List.length_map]
    exact (Schedule.size_pair ..).trans (by rw [Schedule.size_fin])
  have ct : d.letters.countP id = hits h p dir * a.rows.size := by
    rw [letters]
    exact copies (List.finRange (h+1)) a.rows.entries (fun i => flag h p dir i.val)
  have pos : 0 < a.rows.size := List.length_pos_of_mem (a.rows.covers z.2)
  have eq : (d.letters.length:ℚ) * d.bit.p = (d.letters.countP id:ℚ) := d.balance
  rw [len,ct,Nat.cast_mul,Nat.cast_mul] at eq
  apply (eq_div_iff (by positivity : (↑(h+1):ℚ) ≠ 0)).2
  apply mul_right_cancel₀ (by positivity : (a.rows.size:ℚ) ≠ 0)
  exact (show d.bit.p * (↑(h+1):ℚ) * ↑a.rows.size =
    ↑(h+1)*↑a.rows.size*d.bit.p by ring).trans eq

def address (h : ℕ) : (l : List (SpareCopies.Factor F)) → cells (h+1) l → List ℕ
  | [], _ => []
  | _::l, z => z.1.1.val :: address h l z.2

theorem address_len (l : List (SpareCopies.Factor F)) (z : cells (h+1) l) :
    (address h l z).length = l.length := by
  induction l with
  | nil => rfl
  | cons a l ih => simp only [address,List.length_cons,ih]

structure Fraction where
  top : ℤ
  den : ℕ

def Fraction.read (q : Fraction) : ℚ := q.top / (q.den:ℚ)

def fraction (h p : ℕ) (dir : Bool) (a : List ℕ) : Fraction :=
  ⟨((a.countP (flag h p dir) * (h+1) : ℕ) : ℤ) - ((a.length * hits h p dir : ℕ) : ℤ), h+1⟩

theorem read_eq (h p : ℕ) (dir : Bool) (a : List ℕ) :
    (fraction h p dir a).read = (a.countP (flag h p dir) : ℚ) -
      a.length*((hits h p dir : ℚ)/↑(h+1)) := by
  simp only [Fraction.read,fraction,Int.cast_sub,Nat.cast_mul,Int.cast_mul,Int.cast_natCast]
  have hp : (↑(h+1):ℚ) ≠ 0 := by positivity
  field_simp

theorem run_grade {l : List (SpareCopies.Factor F)} (h p : ℕ)
    (r : F) (dir : Bool) (u : Decisions l) (small : ∀ a ∈ l, a.rows.size ≤ P)
    (z : cells (h+1) l) :
    (Replay.run h p r dir u small).grade z = (fraction h p dir (address h l z)).read := by
  induction u with
  | nil => simp [Replay.run,Full.unit,address,read_eq]
  | @cons a l e rest ih =>
    let _ := e
    simp only [Replay.run,Full.product,Full.combined,ih,values,bias _ _ _ _ _ _ z.1,
      address,read_eq,List.countP_cons,List.length_cons]
    have hsrc : (channel h p r dir a (small a List.mem_cons_self)).source z.1 =
        flag h p dir z.1.1.val := by cases dir <;> rfl
    rw [hsrc]
    cases flag h p dir z.1.1.val <;> simp <;> ring

end ThinMatmul.IntegralAlgebra.Initial.Replay.GradeMeter
