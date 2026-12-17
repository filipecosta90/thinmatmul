import MeshGenerate

/-! Paid construction of the dyadic schedule and decoding of one axis.
Powers of two on interval i use at most i doublings. -/
set_option autoImplicit false
set_option maxHeartbeats 1100000
set_option maxRecDepth 5000
namespace ThinMatmul.Aspect.Splits.Mesh
open MultiState (Leg)
open ThinMatmul.Dyadic (Pair)
open Population (r ell)
variable {n d : ℕ} {w : Choice} {z : Leg → ℝ} {q : Pair}


namespace Generate
open ThinMatmul.Dyadic
variable {k l : ℕ}

def bandList (h : ℕ) : (m k : ℕ) → List Pair × ℕ
  | _,0 => ([],1)
  | m,k+1 =>
      let a := bandList h (m+1) k
      (⟨m+1,h⟩::a.1,a.2+7)

theorem band_eq (h m k : ℕ) : bandList h m k = (band m h k,1+7*k) := by
  induction k generalizing m with
  | zero => rfl
  | succ k ih =>
    rw [bandList,ih,band]
    exact Prod.ext rfl (by dsimp;omega)

def intervals (l : ℕ) : ℕ → List Pair × ℕ
  | 0 => ([],1)
  | b+1 =>
      let earlier := intervals l b
      let m := visits b l
      let next := bandList (stride b l) m m
      (earlier.1 ++ next.1,earlier.2+next.2+4*earlier.1.length+8*(b+1)+12)

theorem intervals_eq (l b : ℕ) : (intervals l b).1 = schedule l b := by
  induction b with
  | zero => rfl
  | succ b ih =>
    rw [intervals,band_eq,schedule]
    simp only [ih]

theorem intervals_cost (l b : ℕ) :
    (intervals l b).2 ≤ 32*(b+1)*((schedule l b).length+b+1) := by
  induction b with
  | zero => simp [intervals,schedule]
  | succ b ih =>
    rw [intervals,band_eq,schedule,List.length_append,band_length]
    simp only [intervals_eq]
    nlinarith

def plan (n : ℕ) : List Pair × ℕ :=
  let t := intervals (level n) n
  (t.1,t.2+10*(n+1))

theorem plan_eq (n : ℕ) : (plan n).1 = pairs n := intervals_eq _ _

theorem plan_cost (n : ℕ) : (plan n).2 ≤ 42*(n+1)*((pairs n).length+n+1) := by
  change (intervals (level n) n).2 + 10*(n+1) ≤ 42*(n+1)*((schedule (level n) n).length+n+1)
  nlinarith [intervals_cost (level n) n]

def findAxis (q : Pair) : List Pair → ℕ → Leg × ℕ
  | [], _ => (.x,1)
  | p::l, k =>
    if q=p then
      (if k%3=0 then .x else if k%3=1 then .y else .z,10)
    else
      let next := findAxis q l (k/3)
      (next.1,next.2+10)

theorem lookup_eq (q : Pair) (l : List Pair) (k : ℕ) :
    (findAxis q l k).1 = read q l k ∧ (findAxis q l k).2 ≤ 10*l.length+1 := by
  induction l generalizing k with
  | nil => exact ⟨rfl,by simp [findAxis]⟩
  | cons p l ih =>
    rw [findAxis,read,List.length_cons]
    by_cases h : q=p
    · simp only [h,ite_true]
      exact ⟨trivial,by omega⟩
    have left : (findAxis q l (k/3)).2 ≤ 10*l.length+1 := (ih _).2
    simp only [ite_eq_right h]
    exact ⟨(ih _).1,by omega⟩

end Generate
end ThinMatmul.Aspect.Splits.Mesh
