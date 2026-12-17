import ThinMatmul.PackedFourierChain

namespace ThinMatmul.Aspect.Scale
open PackedFourier (Orders carry played leftover)
open Lean.Grind MultiTensor
open PackedBranch (Dots Shapes config times Job Group batches finalDots volume)
open SingleRun (Lists run issued admissible)
open MultiState (Split Config)
universe u
variable {K : Type u} [CommRing K] {s n : Nat}
  {F G W : Shapes s} {V : Dots}

structure Loan where
  size : Nat
  blocks : List (List Job)
  take : Dots

namespace Loan

def trace (ts : List Loan) : Lists := ts.map (fun t => batches t.blocks)

noncomputable def back (n : Nat) (t : Loan) :=
  times (finalDots (n^50) t.blocks t.take)
    (volume (SingleRun.count n t.blocks) (SingleRun.right n (batches t.blocks)))

noncomputable def pay (n : Nat) (V : Dots) (t : Loan) :=
  times (leftover V t.take) (back n t)

noncomputable def roll (n : Nat) (V : Dots) : List Loan → Dots
  | [] => V
  | t::ts => roll n (pay n V t) ts

theorem pay_eq (n : Nat) (V : Dots) (t : Loan) (i : Fin 3) :
    pay n V t i = V i / t.take i * back n t i := rfl

theorem roll_append (n : Nat) (V : Dots) (ts us : List Loan) :
    roll n V (ts++us) = roll n (roll n V ts) us := by
  induction ts generalizing V with
  | nil => rfl
  | cons t ts ih => exact ih _

end Loan
open Loan

inductive Route (s n : Nat) : List Loan → Shapes s → Shapes s → Type
  | done {F : Shapes s} : Route s n [] F F
  | step {a b : Nat} {bs : List (List Job)} {F G : Shapes a} {L : Dots} {ts : List Loan} {W : Shapes s}
      (π : Split s a b) (E : Shapes b)
      (g : Group a (n^50) bs L F G)
      (tail : Route s n ts (π.join G E) W) :
      Route s n (⟨a,bs,L⟩::ts) (π.join F E) W

namespace Route
variable {ts us : List Loan}

noncomputable def append (p : Route s n ts F G) (q : Route s n us G W) : Route s n (ts++us) F W := by
  induction p with
  | done => exact q
  | step π E g _ ih => exact .step π E g (ih q)

open scoped Classical in
noncomputable def play (p : Route s n ts F G) (hn : 0 < n)
    (small : ∀ l ∈ trace ts, admissible n l)
    (supply : ∀ l ∈ trace ts, Orders K n l) (I : Nat) (V : Dots)
    (reader : Group.Reader K := Group.direct K) :
    Restriction ((config I V F).tensor K)
      ((config (run n I (trace ts)) (roll n V ts) G).tensor K) := by
  induction p generalizing I V with
  | done => exact Restriction.pass (Config.distinct _)
  | @step a b bs F J L ts W π E g tail ih =>
    let t := Loan.mk a bs L
    let f := played g I (Nat.pow_pos hn)
      (small _ List.mem_cons_self) (supply _ List.mem_cons_self) reader
    exact (carry π E V f).thenDo (ih (fun l h => small l (List.mem_cons_of_mem _ h))
      (fun l h => supply l (List.mem_cons_of_mem _ h)) (issued n I (batches bs)) (pay n V t))

end Route
end ThinMatmul.Aspect.Scale
