import StraightBasic
import StraightRecursiveCost

namespace ThinMatmul.Straight
open PacketPeeling RecursivePacket PacketRecovery ScanCost
variable {A I O : Type} {r : Bank A} {d D w : Nat}

theorem peeling [DecidableEq I] (l : List (Repair I O))
    (x : A → Input I) (y : A → Input O) (z : r (fun _ => 0))
    (hx : Available r x) (hy : Available r y) :
    Spent r (work l) (fun s => Available s (fun a => PacketPeeling.run (y a) l (x a))) := by
  induction l generalizing r x with
  | nil => exact Spent.pure hx
  | cons g l ih =>
    rw [PacketPeeling.work,List.map_cons,List.sum_cons]
    let new := fun a => y a g.check - (g.sources.map (x a)).sum
    have gate : Spent r (g.sources.length+1) (fun s => s new) :=
      (Spent.total _ _ z (fun i _ => hx i)).seq fun _ up w => Spent.sub (up (hy g.check)) w
    refine gate.seq ?_
    intro s up h
    refine ih (fun a => update (x a) g.dst (new a)) (up z) ?_ (fun j => up (hy j))
    intro i
    by_cases eq : i = g.dst
    · simp only [update,eq,ite_true];exact h
    simp only [update,ite_eq_right eq]
    exact up (hx _)

theorem repair (P : RecursivePacket.Plan w) : Can P.cost P.eval := by
  induction P with
  | one => exact fun _ _ _ _ h => Spent.pure (fun _ => h 0)
  | @join n y P x ih =>
    intro A r v z h
    have q := peeling y (fun i => v i ∘ middle) (fun i => v i ∘ last)
      z (fun _ => h _) (fun _ => h _)
    have t := q.seq (m:=P.cost) (Q:=fun s => Available s (fun i =>
        P.eval (PacketPeeling.run (v i ∘ last) y (v i ∘ middle))))
      (fun s rs p => ih _ s _ (rs z) p)
    exact t.seq (fun _ up hz => peeling x (fun i => v i ∘ first) _ (up z)
      (fun _ => up (h _)) hz)

/-- Unlike a dense decoder bound, this witness uses no scalar gate,
even when some integer coefficients have large absolute value. -/
structure Sparse (d : Nat) extends MarkedRows.Code Int 1 8 d where
  ample : 48 ≤ D
  cheap : ∀ good : Nat → Bool, cutoff (1*d) (2*8) ≤ (List.range d).countP good →
    Can (96*w) (PacketRecovery.decode (C good) good)

open Sampler.Greedy
open PacketExpansion

/-- The program uses the generated packet layout and the first live
singleton check at every repair. -/
def sparseCode (hd : 0 < d) : Sparse d := by
  let C := Sampler.Greedy.marked Int (a:=1) (b:=8) (by decide) (by decide) hd
  refine ⟨C,by change 48 ≤ cutoff (4608*8) 1; decide,?_⟩
  intro good enough
  have h := marked_parameters (by decide : 0 < 1) (by decide : 1 ≤ 8) hd
  let f := format h.1 h.2.1 h.2.2.2.2
  let t := holes f.sample d good
  let p := plan f.c (fun i => decide (i ∈ t))
  let pick := pickAt f.sample f.length hd h.2.2.1 good
  have few : 384*t.length < f.w := erasure_bound f.sample f.hits good enough
  have sub : t.Sublist (List.finRange (4*f.w)) := List.filter_sublist
  have cp : p.cost ≤ 96*f.w :=
    (plan_correct.{0} f.c (fun i => decide (i ∈ t))
      (by rw [count_sublist sub]; exact few)).1
  change Can (96*f.w) (decode (p.coefficients pick) good)
  intro A r x z supplied
  have vals : Available r (fun i => masked good (x i) ∘ pick) := by
    intro j
    simp only [Function.comp_apply,masked]
    split <;> first | exact supplied _ | exact z
  exact ((repair p) A r _ z vals).relax cp |>.post fun _ _ e j => by
    simp only [Plan.decode_eval]
    exact e j

theorem sparse (hd : 0 < d) : Nonempty (Sparse d) := ⟨sparseCode hd⟩

theorem sparse_budget (hd : 0 < d) :
    let k := cutoff (1*d) (2*8)
    let D := (sparseCode hd).D
    Budget (allTables d D k) ((96+D)*d) d (2*d) :=
  total_budget ..

end ThinMatmul.Straight
