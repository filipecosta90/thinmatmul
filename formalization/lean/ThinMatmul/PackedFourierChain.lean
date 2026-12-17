import ThinMatmul.PackedFourierCarry

/-! Composition of packed groups. The list records the number of
active roots and the ordered job blocks in each group. This determines
both the copy count and the three final dot sizes independently of the
transform lengths used for a particular localization. -/
namespace ThinMatmul.PackedFourier
open Lean.Grind MultiTensor
open PackedBranch (Dots Shapes config times Job Group batches pools Layouts)
open SingleRun (Lists sizes run issued admissible returned)
open Population (ell r)
open ThinMatmul.Dyadic (level)
open MultiState (Split Config)
universe u
variable {K : Type u} [CommRing K] {s n d M a b : Nat}
  {F G W : Shapes s} {V : Dots}

structure Ticket where
  size : Nat
  blocks : List (List Job)

def trace (ts : List Ticket) : Lists := ts.map (fun t => batches t.blocks)

def loan (s n : Nat) := PackedBranch.loan s (level n) (ell n)

noncomputable def pay (n : Nat) (V : Dots) (t : Ticket) :=
  times (leftover V (loan t.size n)) (returned t.size n t.blocks)

noncomputable def roll (n : Nat) (V : Dots) : List Ticket → Dots
  | [] => V
  | t::ts => roll n (pay n V t) ts

theorem pay_eq (n : Nat) (V : Dots) (t : Ticket) (i : Fin 3) :
    pay n V t i = V i / (2^(SingleRun.loan 29 n*t.size)) * returned t.size n t.blocks i := by
  unfold pay times leftover loan
  rw [SingleRun.loan_eq]

theorem roll_append (n : Nat) (V : Dots) (ts us : List Ticket) :
    roll n V (ts++us) = roll n (roll n V ts) us := by
  induction ts generalizing V with
  | nil => rfl
  | cons t ts ih => exact ih _

inductive Chain (s n : Nat) : List Ticket → Shapes s → Shapes s → Type
  | done {F : Shapes s} : Chain s n [] F F
  | step {a b : Nat} {bs : List (List Job)} {F G : Shapes a} {ts : List Ticket} {W : Shapes s}
      (π : Split s a b) (E : Shapes b)
      (g : Group a (n^50) bs (loan a n) F G)
      (tail : Chain s n ts (π.join G E) W) :
      Chain s n (⟨a,bs⟩::ts) (π.join F E) W

namespace Chain
variable {ts us : List Ticket}

noncomputable def append (p : Chain s n ts F G) (q : Chain s n us G W) : Chain s n (ts++us) F W := by
  induction p with
  | done => exact q
  | step π E g _ ih => exact .step π E g (ih q)

/-- Build a step from the dyadic schedule, without supplying a branch
restriction, a rank or any inequalities on pool counts. -/
noncomputable def layout {f : Fin 3 → PackedPool.Plan} {bs : List (List Job)}
    {F G : Shapes a} (π : Split s a b) (E : Shapes b)
    (hn : 257 ≤ n) (hd : n ≤ d) (run : a ∈ sizes n d) (hm : M^2 ≤ n)
    (data : ∀ i, SingleRun.Schedule a n M (f i)) {bands : List Nat}
    (member : bands ∈ SingleRun.mesh n)
    (plan : Layouts a bs (pools (fun i => (data i).moves) (level n) (ell n) bands) F G)
    (tail : Chain s n ts (π.join G E) W) :
    Chain s n (⟨a,bs⟩::ts) (π.join F E) W :=
  .step π E (SingleRun.reserve hn hd run hm data member plan) tail

open scoped Classical in
noncomputable def play (p : Chain s n ts F G) (hn : 0 < n)
    (small : ∀ l ∈ trace ts, admissible n l)
    (supply : ∀ l ∈ trace ts, Orders K n l) (I : Nat) (V : Dots)
    (reader : Group.Reader K := Group.direct K) :
    Restriction ((config I V F).tensor K)
      ((config (run n I (trace ts)) (roll n V ts) G).tensor K) := by
  induction p generalizing I V with
  | done => exact Restriction.pass (Config.distinct _)
  | @step a b bs F J ts W π E g tail ih =>
    let t := Ticket.mk a bs
    let f := played g I (Nat.pow_pos hn)
      (small _ List.mem_cons_self) (supply _ List.mem_cons_self) reader
    exact (carry π E V f).thenDo (ih (fun l h => small l (List.mem_cons_of_mem _ h))
      (fun l h => supply l (List.mem_cons_of_mem _ h)) (issued n I (batches bs)) (pay n V t))

end Chain
end ThinMatmul.PackedFourier
