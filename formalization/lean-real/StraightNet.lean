import StraightCompile
import ThinMatmul.IntegerGates
import ThinMatmul.PanelSchedule

namespace ThinMatmul.Straight
open Transpose (Network put scatter)
variable {A I J O R : Type} {r : Bank A} {n : Nat}
section
variable [DecidableEq R]

theorem put_ok {x : A → R → Int} (hx : Available r x)
    (i : R) {v : Signal A} (hv : r v) :
    Available r (fun a => put (x a) i (v a)) := by
  intro j
  by_cases e : j = i
  · simpa only [put,e,ite_true] using hv
  simpa only [put,ite_eq_right e] using hx j

theorem scatter_ok (l : List I) (idx : I → R) (x : A → I → Int)
    (zero : r (fun _ => 0)) (hx : ∀ i ∈ l, r (fun a => x a i)) :
    Spent r l.length (fun s => Available s (fun a => scatter idx (x a) l)) := by
  induction l using snoc_ind with
  | nil => exact Spent.pure (fun _ => zero)
  | snoc l i ih =>
    rw [List.length_append,List.length_cons,List.length_nil]
    refine (ih (fun j hj => hx j (List.mem_append_left _ hj))).seq ?_
    intro s rs v
    refine (Spent.add (v (idx i)) (rs (hx i (by simp)))).post ?_
    intro t st q
    simp only [scatter,List.foldl_append,List.foldl_cons,List.foldl_nil]
    exact put_ok (x:=fun a => scatter idx (x a) l) (fun j => st (v j)) _ q

theorem gates_ok (l : List (Transpose.Gate Int R)) (ok : IntegerGates.Plain l)
    (x : A → R → Int) (zero : r (fun _ => 0)) (hx : Available r x) :
    Spent r (l.map Transpose.Gate.cost).sum (fun s =>
      Available s (fun a => l.foldl Transpose.Gate.run (x a))) := by
  induction l generalizing r x with
  | nil => exact Spent.pure hx
  | cons g l ih =>
    rw [List.map_cons,List.sum_cons]
    have t : Spent r g.cost (fun s =>
        Available s (fun a => Transpose.Gate.run (x a) g)) := by
      cases g with
      | clear i => exact Spent.pure (put_ok hx i zero)
      | scale c i => exact False.elim (ok c i List.mem_cons_self)
      | add i j => exact (Spent.add (hx i) (hx j)).post fun _ up h => put_ok (x:=x) (fun k => up (hx k)) i h
      | sub i j => exact (Spent.sub (hx i) (hx j)).post fun _ up h => put_ok (x:=x) (fun k => up (hx k)) i h
    exact t.seq fun _ up h => ih (fun c i e => ok c i (List.mem_cons_of_mem _ e)) _ (up zero) h
end

theorem network (N : Network Int I O) (h : IntegerGates.Plain N.gates) :
    Can N.cost N.eval := by
  intro A r x z hx
  letI := N.eqReg
  refine (scatter_ok N.inputs.entries N.input x z (fun i _ => hx i)).seq ?_
  intro s up h₀
  exact (gates_ok N.gates h _ (up z) h₀).post fun _ _ p o => p (N.output o)

theorem adder (P : PacketRecovery.Adder O I) :
    Can P.cost P.eval := by
  induction P with
  | finish g =>
    intro A r x z hx
    refine Spent.pure ?_
    intro o
    simp only [PacketRecovery.Adder.eval]
    cases g o with
    | none => exact z
    | some j => exact hx j
  | step i j P ih =>
    intro A r x z hx
    refine (Spent.add (hx i) (hx j)).seq ?_
    intro s up q
    apply ih _ s (fun a => PacketRecovery.Adder.push (x a) (x a i + x a j)) (up z)
    rintro (_ | k)
    · exact q
    exact up (hx k)

end ThinMatmul.Straight
