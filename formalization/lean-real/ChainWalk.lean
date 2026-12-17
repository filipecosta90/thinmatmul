import ChainTerminal
import GroupSizeBoundary

/-! Walk the actual list of packed groups, charging each ticket once. -/
namespace ThinMatmul.ChainRows
open IntegralAlgebra (K)
open PackedFourier (Ticket Chain loan Orders trace roll pay played carry)
open PackedBranch (Dots Shapes config Group batches Job)
open SingleRun (admissible issued)
open GroupSize (Regular)
open MultiState (Config Split)
open MultiTensor (Tensor Restriction)
noncomputable section
variable {m n d C P Q B s : ℕ} {hm : 0 < m}
  {A Z : Tensor (K hm)} {F G : Shapes s} {ts : List Ticket}
  {r : Arrays (K hm)} {fee : Ticket → Limit}

def bill (fee : Ticket → Limit) (ts : List Ticket) : Limit :=
  ts.foldr (fun t w => fee t + w) wiring

def Room (r : Arrays (K hm)) (s : ℕ) (A Z : Tensor (K hm)) : Prop :=
  ∀ D : Config s, Regular D.factors → Restriction A (D.tensor (K hm)) →
    Restriction (D.tensor (K hm)) Z → r.fits (D.tensor (K hm))

/-- Membership retains the exact active layout and the plans inside
it. Equal job counts alone would not identify a branch policy. -/
inductive Occurs {a : ℕ} {bs : List (List Job)} {U W : Shapes a}
    (g : Group a (n^50) bs (loan a n) U W) :
    {ts : List Ticket} → {F G : Shapes s} → Chain s n ts F G → Prop
  | head {t : ℕ} {ts : List Ticket} {G : Shapes s} (π : Split s a t) (E : Shapes t)
      (tail : Chain s n ts (π.join W E) G) : Occurs g (.step π E g tail)
  | next {u t : ℕ} {l : List (List Job)} {V X : Shapes u} {ts : List Ticket} {G : Shapes s}
      (π : Split s u t) (E : Shapes t) (j : Group u (n^50) l (loan u n) V X)
      (tail : Chain s n ts (π.join X E) G) (mem : Occurs g tail) : Occurs g (.step π E j tail)

def Each (r : Arrays (K hm)) (s n d C P Q B : ℕ) (fee : Ticket → Limit)
    (A Z : Tensor (K hm)) (ts : List Ticket) {F G : Shapes s} (p : Chain s n ts F G) (hn : 0 < n)
    (small : ∀ l ∈ trace ts, admissible n l)
    (supply : ∀ l ∈ trace ts, Orders (K hm) n l) (reader : Group.Reader (K hm)) : Prop :=
  ∀ {a b : ℕ} {bs : List (List Job)} {U W : Shapes a} (π : Split s a b) (E : Shapes b)
    (g : Group a (n^50) bs (loan a n) U W) (mem : Ticket.mk a bs ∈ ts) (I : ℕ) (V : Dots),
    Occurs g p →
    let j := List.mem_map_of_mem (f := fun t : Ticket => batches t.blocks) mem
    let h := carry π E V (played g I (Nat.pow_pos hn) (small _ j) (supply _ j) reader)
    Regular (π.join U E) →
    Restriction A ((config I V (π.join U E)).tensor (K hm)) →
    Restriction ((config (issued n I (batches bs)) (pay n V ⟨a,bs⟩) (π.join W E)).tensor (K hm)) Z →
    ∀ i j, r.Computes n d C P Q B (fee ⟨a,bs⟩) i j h

set_option maxRecDepth 3000 in
set_option maxHeartbeats 1200000 in
theorem walk (room : Room r s A Z) (p : Chain s n ts F G) (hn : 0 < n)
    (small : ∀ l ∈ trace ts, admissible n l)
    (supply : ∀ l ∈ trace ts, Orders (K hm) n l) (reader : Group.Reader (K hm))
    (ready : Each r s n d C P Q B fee A Z ts p hn small supply reader)
    (I : ℕ) (V : Dots) (reg : Regular F)
    (pre : Restriction A ((config I V F).tensor (K hm)))
    (post : Restriction ((config (SingleRun.run n I (trace ts)) (roll n V ts) G).tensor (K hm)) Z)
    (i j) : r.Computes n d C P Q B (bill fee ts) i j (p.play hn small supply I V reader) := by
  classical
  induction p generalizing I V with
  | done => exact Arrays.identity (Config.distinct _) i j
  | @step a b bs U W ts T π E g tail ih =>
    let t := Ticket.mk a bs
    let J := issued n I (batches bs)
    let D := pay n V t
    let mid := config J D (π.join W E)
    let h := carry π E V (played g I (Nat.pow_pos hn)
      (small _ List.mem_cons_self) (supply _ List.mem_cons_self) reader)
    let small' := fun l (h : l ∈ trace ts) => small l (List.mem_cons_of_mem _ h)
    let supply' := fun l (h : l ∈ trace ts) => supply l (List.mem_cons_of_mem _ h)
    let after := (tail.play hn small' supply' J D reader).thenDo post
    have u := (GroupSize.joined ..).mp reg
    have reg' : Regular (π.join W E) := (GroupSize.joined ..).mpr ⟨u.1.group g,u.2⟩
    let k := r.positions _ (room mid reg' (pre.thenDo h) after)
    have first := ready π E g List.mem_cons_self I V (.head π E tail) reg pre after i k
    have rest : Each r s n d C P Q B fee A Z ts tail hn small' supply' reader :=
      fun π' E' g' ht i v h => ready π' E' g' (List.mem_cons_of_mem t ht) i v (.next π E g tail h)
    exact first.seq (ih small' supply' rest J D reg' (pre.thenDo h) post k j)

end
end ThinMatmul.ChainRows
