import StraightNet

namespace ThinMatmul.Straight
open ScanCircuit
variable {A I J R : Type} {r : Bank A}

theorem lookup_ok [DecidableEq I] (l : List I) (f : A → I → J → Int)
    (z : r (fun _ => 0)) (h : ∀ i ∈ l, Available r (fun a => f a i))
    (i : I) (j : J) :
    r (fun a => lookup i (fun _ => 0) (l.map fun k => (k,f a k)) j) := by
  induction l with
  | nil => exact z
  | cons k l ih =>
    simp only [List.map_cons,lookup]
    split
    · exact h k List.mem_cons_self j
    exact ih (fun u hu => h u (List.mem_cons_of_mem _ hu))

variable [DecidableEq I] [DecidableEq J] (N : Transpose.Network Int J I)
    (mark : I → Bool) (d : Nat)

theorem start_ok (base : IntegerGates.Plain N.gates) (i : Nat) :
    Can (costStart N mark 1 8 d) (fun x => runStart N mark 1 8 d x i) := by
  intro A r x z h
  let v := fun a t => x a (turn (d-i) t)
  have all : ∀ n, Spent r (((List.range n).map fun j =>
        (keys N mark 1 8 d j).length * N.cost).sum)
      (fun s => ∀ p q, s (fun a => layer N mark 1 8 d (v a) n p q)) := by
    intro n
    induction n with
    | zero => exact Spent.pure (fun _ _ => h _)
    | succ n ih =>
      rw [List.range_succ,List.map_append,List.sum_append,List.map_cons,List.map_nil,
        List.sum_cons,List.sum_nil,Nat.add_zero]
      refine ih.seq ?_
      intro s up hm
      let L := keys N mark 1 8 d n
      let F := fun a (k : List I × List J) => N.eval
        (fun c => layer N mark 1 8 d (v a) n k.1 (c::k.2))
      have next := Spent.each (r:=s) (n:=N.cost) L
        (fun k u => Available u (fun a => F a k))
        (fun _ _ _ pq h i => pq (h i))
        (fun _ _ q sq => network N base A q _ (sq (up z)) (fun _ => sq (hm _ _)))
      refine next.post ?_
      intro u su hh p q
      simp only [layer,ScanCircuit.next]
      cases p.getLast? with
      | none => exact su (up z)
      | some b => exact lookup_ok L F (su (up z)) hh _ b
  exact (all d).post fun _ _ val w => val _ _

end ThinMatmul.Straight
