import KernelCost
/-! Prices for the recurrence in each direction and for each polynomial
projection on row positions. A failed read costs a branch visit. -/
set_option autoImplicit false
set_option maxHeartbeats 850000
namespace ThinMatmul.IntegralAlgebra.Modular.Charge
open ReaderSwap ReaderResidue PolynomialSplit
variable {m n d h a b t : ℕ} {s : Bool} {hm : 0 < m}

def sumCalls {I : Type} (l : List I) (f : I → K hm) (hf : ∀ i, Ticket a (f i)) :
    Ticket (l.length*(a+2)+1) (Panel.total l f) := by
  induction l with
  | nil => exact Ticket.zero.weaken (by omega)
  | cons i l ih =>
    rw [List.length_cons,Nat.succ_mul]
    exact (((hf i).add ih).tick 1).weaken (by omega)

def readH {u v : ℕ} {f : Grid u v → K hm} (hf : ∀ i, Ticket a (f i)) (i j : ℕ) :
    Ticket (a+2) (ReaderSwap.read f i j) := by
  unfold ReaderSwap.read
  split
  · split
    · exact (hf _).tick 2
    exact (Ticket.zero.tick 1).weaken (by omega)
  exact Ticket.zero.weaken (by omega)

def solvePrice (n a : ℕ) := (n+1)*(a+6)+3

def coeffH {f : QuotientRows (K hm) s n} (hf : ∀ i, Ticket a (f i))
    (j : Grid (a1 s n) (n+1)) : Ticket (solvePrice n a) (coeff f j) := by
  unfold solvePrice
  cases s with
  | false =>
    exact ((hf j).tick 1).weaken (by rw [Nat.succ_mul]; omega)
  | true =>
    have fw (i k : ℕ) : Ticket (i*(a+6)+1) (forward f i k) := by
      induction i generalizing k with
      | zero => exact Ticket.zero.weaken (by omega)
      | succ i ih =>
        rw [forward,Nat.succ_mul]
        exact (((readH hf _ _).add (ih _)).tick 3).weaken (by omega)
    have bw (i k : ℕ) : Ticket (i*(a+6)+1) (backward f i k) := by
      induction i generalizing k with
      | zero => exact Ticket.zero.weaken (by omega)
      | succ i ih =>
        rw [backward,Nat.succ_mul]
        exact (((ih _).sub (readH hf _ _)).tick 2).weaken (by omega)
    change Ticket _ (solve f j.1.val j.2.val)
    unfold solve
    split
    · exact ((fw _ _).tick 2).weaken
        (Nat.add_le_add_right (Nat.mul_le_mul_right _ (by omega)) 3)
    exact ((bw _ _).tick 2).weaken
      (Nat.add_le_add_right (Nat.mul_le_mul_right _ j.2.isLt.le) 3)

def dirs {x : Exchange (K hm) s n} (hx : ∀ i, Ticket a (x i)) (z : Copy s n) (k : Fin (n+1)) :
    Ticket ((a+3)+(a+3)+2) (directions x z k) := by
  apply Ticket.sub
  all_goals split
  all_goals first | exact (readH hx _ _).tick 1 | exact Ticket.zero.weaken (by omega)

def quotientPrice (s : Bool) (n a : ℕ) := p s n*(a+5)+1

def quot {x : ReaderSwap.Array (K hm) s n} (hx : ∀ i k, Ticket a (x i k))
    (z : Grid (n+1) (a1 s n)) : Ticket (quotientPrice s n a) (quotient x z) := by
  unfold quotient quotientPrice
  apply Ticket.weaken (sumCalls _ _ (a:=a+3) ?_) (by rw [List.length_finRange])
  intro j
  unfold shifted
  split
  · split
    · exact (hx _ _).tick 3
    exact (Ticket.zero.tick 2).weaken (by omega)
  exact Ticket.zero.weaken (by omega)

def back {f : Rows (K hm) t} {e : Poly (K hm)} (hf : ∀ j k, Ticket a (f j k))
    (he : ∀ k, Ticket b (e k)) (j : Fin (t+1)) (k : ℕ) :
    Ticket (t*(a+4)+b+2) (BinarySplit.backwards 1 t f e j k) := by
  induction t generalizing k with
  | zero =>
    rw [show j = 0 by omega,Nat.zero_mul,Nat.zero_add]
    exact (he _).tick 2
  | succ t ih =>
    rw [Nat.succ_mul]
    cases j using Fin.cases with
    | zero =>
      exact (((hf 0 k).add (Ticket.shifted (fun v => ih (f:=tail f) (fun j => hf _) 0 v) 1 k)).tick 2).weaken (by omega)
    | succ j =>
      exact ((ih (f:=tail f) (fun j => hf _) j k).tick 2).weaken (by omega)

def rowPrice (s : Bool) (n a : ℕ) :=
  let c := solvePrice n (quotientPrice s n a)
  a + ((c+3)+(c+3)+2) + 2 + 1

def restorePrice (s : Bool) (n a : ℕ) :=
  let c := rowPrice s n a
  p s n*(c+4)+(p s n*(c+3)+1+1)+2

def undoH {x : ReaderSwap.Array (K hm) s n} (hx : ∀ i k, Ticket a (x i k))
    (i : Fin (n+1)) (j : Fin (p s n+1)) (k : ℕ) :
    Ticket (restorePrice s n a) (decode x i j k) := by
  have rowH (z u) : Ticket (rowPrice s n a) (ReaderSwap.row (restore x) i z u) := by
    unfold ReaderSwap.row
    split
    · exact (Ticket.sub (hx _ _) (dirs (coeffH (quot hx)) _ _)).tick 1
    exact Ticket.zero.weaken (by unfold rowPrice;dsimp;omega)
  apply back rowH
  intro v
  have t := sumCalls (List.finRange (p s n))
    (fun j => shift j.val (ReaderSwap.row (restore x) i j) (p s n+v))
    (fun j => Ticket.shifted (rowH j) _ _)
  rw [List.length_finRange] at t
  exact t.neg

end ThinMatmul.IntegralAlgebra.Modular.Charge
