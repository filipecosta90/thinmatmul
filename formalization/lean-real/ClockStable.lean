import LivePath

/-! Read each requested symbol from the first still available root
bearing that symbol. Distinct occurrences remain in their prior order.
At most s² symbol comparisons are needed for two lists of length s. -/
set_option maxHeartbeats 600000
set_option maxRecDepth 4200
namespace ThinMatmul.LiveCap.Computed
open MultiState PackedBranch PackedHistory ClockPlan
open RunClock (State Counts)
open ThinMatmul.Dyadic (Pair)
variable {I J : Type} {s n : ℕ} {F G : Shapes s} {j : Job} {jobs : List Job}

variable (f : I → J) [DecidableEq J]

structure Pick (v : J) (l : List I) where
  chosen : I
  rest : List I
  tests : ℕ
  count : tests ≤ l.length
  exact : f chosen = v
  perm : (chosen::rest).Perm l

def first (v : J) (l : List I) (h : v ∈ l.map f) : Pick f v l := by
  match l with
  | [] => exact False.elim (by simp at h)
  | i::l =>
    if e : f i = v then
      exact ⟨i,l,1,by simp,e,List.Perm.refl _⟩
    else
      have t : v ∈ l.map f := (List.mem_cons.mp h).resolve_left (Ne.symm e)
      let p := first v l t
      exact ⟨p.chosen,i::p.rest,p.tests+1,Nat.succ_le_succ p.count,p.exact,
        (List.Perm.swap i p.chosen p.rest).trans (p.perm.cons i)⟩

structure Lift (z : List I) (r : List J) where
  order : List I
  tests : ℕ
  count : tests ≤ z.length*r.length
  perm : order.Perm z
  exact : order.map f = r

def matchUp (r : List J) (z : List I) (h : (z.map f).Perm r) : Lift f z r := by
  match r with
  | [] => exact ⟨z,0,by simp,List.Perm.refl _,List.perm_nil.mp h⟩
  | v::r =>
    let p := first f v z (h.mem_iff.mpr List.mem_cons_self)
    have tail : (p.rest.map f).Perm r := by
      have e := (p.perm.map f).trans h
      rw [List.map_cons,p.exact] at e
      exact e.cons_inv
    let u := matchUp r p.rest tail
    refine ⟨p.chosen::u.order,p.tests+u.tests,?_,(u.perm.cons _).trans p.perm,
      by rw [List.map_cons,p.exact,u.exact]⟩
    have small : p.rest.length ≤ z.length :=
      (Nat.le_succ _).trans_eq p.perm.length_eq
    rw [List.length_cons,Nat.mul_succ,Nat.add_comm (z.length*r.length)]
    exact Nat.add_le_add p.count (u.count.trans (Nat.mul_le_mul_right _ small))

def lift_perm {l r : List J} (h : l.Perm r) (z : List I) (e : z.map f = l) :
    Lift f z r := matchUp f r z (e.symm ▸ h)

structure Order (F G : Shapes s) where
  index : Fin s → Fin s
  tests : ℕ
  count : tests ≤ s*s
  perm : Interpolate.Reorders index
  exact : F = G ∘ index

def rootOrder (F G : Shapes s) (h : (List.ofFn F).Perm (List.ofFn G)) : Order F G := by
  let e := lift_perm G h.symm (List.finRange s) (list_of_range _)
  have len : s = e.order.length := (e.perm.length_eq.trans List.length_finRange).symm
  let π := fun i : Fin s => e.order.get (Fin.cast len i)
  have eq : (List.finRange s).map π = e.order :=
    (list_of_range π).trans (list_of_get e.order len)
  refine ⟨π,e.tests,?_,by unfold Interpolate.Reorders; rw [eq];exact e.perm,
    Interpolate.ofFn_inj (by rw [← list_of_range (G ∘ π),← List.map_map,eq,e.exact])⟩
  simpa using e.count

end ThinMatmul.LiveCap.Computed
