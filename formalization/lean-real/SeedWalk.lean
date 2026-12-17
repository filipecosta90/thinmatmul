import SeedTerminal
import SeedUpdates
import SeedRaise
set_option maxRecDepth 5200
set_option maxHeartbeats 1300000
namespace ThinMatmul.ChainRows.Assemble
open scoped ThinMatmul.ChainRows.MoverEq
open ThinMatmul.ChainRows.Runtime
attribute [local csimp] updates returned paid run_eq width_eq storage_eq
open PackedBranch.Parallel (Flow)
open IntegralAlgebra (K)
open PackedFourier (Ticket Chain loan Orders trace roll pay played carry)
open PackedBranch (Dots Shapes config Group batches Job)
open SingleRun (admissible issued)
open GroupSize (Regular)
open MultiState (Config Split)
open MultiTensor (Tensor Restriction)
variable {m n d C P Q B s : ℕ} {hm : 0 < m}
  {A Z : Tensor (K hm)} {F G : Shapes s} {ts : List Ticket}
  {r : Arrays (K hm)} {fee : Ticket → Limit}

def Steps (r : Arrays (K hm)) (s n d C P Q B : ℕ) (fee : Ticket → Limit)
    (A Z : Tensor (K hm)) (ts : List Ticket) {F G : Shapes s} (p : Chain s n ts F G) (hn : 0 < n)
    (small : ∀ l ∈ trace ts, admissible n l)
    (supply : ∀ l ∈ trace ts, Orders (K hm) n l) (reader : Group.Reader (K hm)) : Type :=
  ∀ {a b : ℕ} {bs : List (List Job)} {U W : Shapes a} (π : Split s a b) (E : Shapes b)
    (g : Group a (n^50) bs (loan a n) U W) (mem : Ticket.mk a bs ∈ ts) (I : ℕ) (V : Dots),
    Occurs g p →
    let j := List.mem_map_of_mem (f := fun t : Ticket => batches t.blocks) mem
    let h := carry π E V (played g I (Nat.pow_pos hn) (small _ j) (supply _ j) reader)
    Regular (π.join U E) →
    Nonempty (Restriction A ((config I V (π.join U E)).tensor (K hm))) →
    Nonempty (Restriction ((config (issued n I (batches bs)) (pay n V ⟨a,bs⟩) (π.join W E)).tensor (K hm)) Z) →
    ∀ i j, {t : Arrays.Triple r P Q // Arrays.Runs t n d C B (fee ⟨a,bs⟩) i j h}

variable [DecidableEq r.X] [DecidableEq r.Y] [DecidableEq r.Z]

def journey {ts : List Ticket} {F G : Shapes s} (room : Room r s A Z) (p : Chain s n ts F G) (hn : 0 < n)
    (small : ∀ l ∈ trace ts, admissible n l)
    (supply : ∀ l ∈ trace ts, Orders (K hm) n l) (pick : Flow.Crop.Selector (K hm))
    (ready : Steps r s n d C P Q B fee A Z ts p hn small supply (Flow.Crop.reader pick))
    (I : ℕ) (V : Dots) (reg : Regular F)
    (pre : Nonempty (Restriction A ((config I V F).tensor (K hm))))
    (post : Nonempty (Restriction ((config (SingleRun.run n I (trace ts)) (roll n V ts) G).tensor (K hm)) Z))
    (i : r.Placed ((config I V F).tensor (K hm))) (j : r.Placed ((config (SingleRun.run n I (trace ts)) (roll n V ts) G).tensor (K hm))) : {t : Arrays.Triple r P Q // Arrays.Runs t n d C B (bill fee ts) i j
      (p.play hn small supply I V (Flow.Crop.reader pick))} := by
  match ts,F,G,p with
  | _,_,_,.done => exact Arrays.startRun (n:=n) (d:=d) (C:=C) (P:=P) (Q:=Q) (B:=B) _ i j
  | _,_,_,@Chain.step _ _ a b bs U W ts T π E g tail =>
    let t := Ticket.mk a bs
    let J := issued n I (batches bs)
    let D := pay n V t
    let mid := config J D (π.join W E)
    let small' := fun l (h : l ∈ trace ts) => small l (List.mem_cons_of_mem _ h)
    let supply' := fun l (h : l ∈ trace ts) => supply l (List.mem_cons_of_mem _ h)
    have after : Nonempty (Restriction (mid.tensor (K hm)) Z) := by
      obtain ⟨suf⟩ := post
      exact ⟨(tail.play hn small' supply' J D (Flow.Crop.reader pick)).thenDo suf⟩
    have before : Nonempty (Restriction A (mid.tensor (K hm))) := by
      obtain ⟨pre'⟩ := pre
      let h := carry π E V (played g I (Nat.pow_pos hn)
        (small _ List.mem_cons_self) (supply _ List.mem_cons_self) (Flow.Crop.reader pick))
      exact ⟨pre'.thenDo h⟩
    have u := (GroupSize.joined ..).mp reg
    have reg' : Regular (π.join W E) := (GroupSize.joined ..).mpr ⟨u.1.group g,u.2⟩
    let k := Arrays.allocate r (mid.tensor (K hm)) (by
      obtain ⟨p'⟩ := before
      obtain ⟨s'⟩ := after
      exact room mid reg' p' s')
    let first := ready π E g List.mem_cons_self I V (.head π E tail) reg pre after i k
    let rest : Steps r s n d C P Q B fee A Z ts tail hn small' supply' (Flow.Crop.reader pick) :=
      fun π' E' g' ht i v h => ready π' E' g' (List.mem_cons_of_mem t ht) i v (.next π E g tail h)
    let second := journey room tail hn small' supply' pick rest J D reg' before post k j
    exact ⟨first.val.seq second.val,first.property.seq second.property⟩

end ThinMatmul.ChainRows.Assemble
