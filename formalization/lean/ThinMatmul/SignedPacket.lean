import ThinMatmul.RecursivePacketBridge
import ThinMatmul.PacketTranspose

/-!
# Sparse addition circuits for both packet decoder directions

Represent each intermediate value by a pair of wires whose difference
is the value. A repair adds opposite components of its sources to the
two components of its check. Keeping all untouched coordinates as
wires ensures the work bound uses the actual repair list.
-/
namespace ThinMatmul.SignedPacket
open Lean.Grind ThinMatmul.PacketRecovery ThinMatmul.PacketPeeling
open ThinMatmul.RecursivePacket ThinMatmul.RecursivePacket.Compile
universe u
variable {I C J : Type} {K : Type u} [CommRing K] {w : Nat}

abbrev Port (I : Type) := I × Bool
abbrev Program (I J : Type) := Adder (Port J) (Port I)

def value (x : Port I → K) (i : I) : K := x (i,false) - x (i,true)

def inputs (x : I → K) (z : C → K) : I ⊕ C → K := Sum.elim x z

def split : Port (I ⊕ C) → Port I ⊕ Port C
  | (.inl i,b) => .inl (i,b)
  | (.inr j,b) => .inr (j,b)

def load (x : Port I → K) (z : Port C → K) : Port (I ⊕ C) → K :=
  Sum.elim x z ∘ split

theorem load_value (x : Port I → K) (z : Port C → K) :
    value (load x z) = inputs (value x) (value z) := by
  funext i
  cases i <;> rfl

def addRow (r : Repair I C) (b : Bool) : List (Port (I ⊕ C)) :=
  (Sum.inr r.check,b) :: r.sources.map (fun i => (Sum.inl i,!b))

def repair [DecidableEq I] [DecidableEq C] (r : Repair I C) : Program (I ⊕ C) (I ⊕ C) :=
  let a := pair (row (addRow r false)) (row (addRow r true))
  rewire (tap a) (fun p => if p.1 = Sum.inl r.dst
    then .inr (if p.2 then .inr () else .inl ()) else .inl p)

theorem repair_cost [DecidableEq I] [DecidableEq C] (r : Repair I C) :
    (repair r).cost ≤ 2*(r.sources.length+1) := by
  refine Nat.le_trans (rewire_cost _ _) (Nat.le_trans (tap_cost _) (Nat.le_trans
    (pair_cost _ _) (Nat.le_trans (Nat.add_le_add (row_cost _) (row_cost _)) ?_)))
  simp [addRow,Nat.two_mul]

theorem row_value (l : List I) (x : Port I → K) :
    (l.map (value x)).sum =
      (l.map (fun i => x (i,false))).sum - (l.map (fun i => x (i,true))).sum := by
  induction l with
  | nil => simp; grind
  | cons i l ih => simp only [List.map_cons,List.sum_cons,ih]; unfold value; grind

theorem repair_eval [DecidableEq I] [DecidableEq C] (r : Repair I C) (x : Port (I ⊕ C) → K) :
    value ((repair r).eval x) =
      inputs (update (value x ∘ Sum.inl) r.dst
        (value x (.inr r.check) - (r.sources.map (value x ∘ Sum.inl)).sum))
        (value x ∘ Sum.inr) := by
  rw [repair,rewire_eval,tap_eval,pair_eval]
  funext i
  cases i with
  | inr j => simp [inputs,value]
  | inl j =>
    by_cases eq : j = r.dst
    · subst j
      have e := row_value r.sources (fun p => x (.inl p.1,p.2))
      change (r.sources.map (value x ∘ Sum.inl)).sum = _ at e
      rw [e]
      simp [inputs,value,update,row_eval,addRow,Function.comp_def]
      grind
    · simp [inputs,value,update,eq]

def repairs [DecidableEq I] [DecidableEq C] : List (Repair I C) → Program (I ⊕ C) I
  | [] => .finish (fun p => some (.inl p.1,p.2))
  | a :: l => seq (repair a) (repairs l)

theorem repairs_cost [DecidableEq I] [DecidableEq C] (l : List (Repair I C)) :
    (repairs l).cost ≤ 2 * work l := by
  induction l with
  | nil => exact Nat.le_refl _
  | cons a l ih =>
    rw [repairs]
    apply Nat.le_trans (seq_cost _ _)
    have := repair_cost a
    simp only [work,List.map_cons,List.sum_cons] at *
    omega

theorem repairs_eval [DecidableEq I] [DecidableEq C] (l : List (Repair I C)) (x : Port (I ⊕ C) → K) :
    value ((repairs l).eval x) = run (value x ∘ Sum.inr) l (value x ∘ Sum.inl) := by
  induction l generalizing x with
  | nil => rfl
  | cons a l ih =>
    rw [repairs,seq_eval,ih,repair_eval]
    rfl

def readPorts (r : I → J) : Port I → Option (Port J) := fun p => some (r p.1,p.2)

theorem read_value (r : I → J) (x : Port J → K) :
    value (route (readPorts r) x) = value x ∘ r := rfl

def attach (f : I → J) (p : Program J C) : Program J (I ⊕ C) :=
  rewire (tap p) (fun z => (split z).map (fun t => (f t.1,t.2)) id)

theorem attach_cost (f : I → J) (p : Program J C) : (attach f p).cost ≤ p.cost :=
  Nat.le_trans (rewire_cost _ _) (tap_cost _)

theorem attach_eval (f : I → J) (p : Program J C) (x : Port J → K) :
    value ((attach f p).eval x) = inputs (value x ∘ f) (value (p.eval x)) := by
  rw [attach,rewire_eval,tap_eval]
  funext i
  cases i <;> rfl

def compile : {w : Nat} → Plan w → Program (Fin (4*w)) (Fin w)
  | _, .one => .finish (readPorts (fun _ => 0))
  | _, @Plan.join n py p px =>
    let y := rebase (readPorts (Sum.elim middle last)) (repairs py)
    seq (attach first (seq y (compile p))) (repairs px)

theorem compile_cost (p : Plan w) : (compile p).cost ≤ 2*p.cost := by
  induction p with
  | one => exact Nat.le_refl _
  | join py p px ih =>
    rw [compile,Plan.cost]
    refine Nat.le_trans (seq_cost _ _) (Nat.le_trans (Nat.add_le_add
      (Nat.le_trans (attach_cost _ _) (Nat.le_trans (seq_cost _ _)
        (Nat.add_le_add (Nat.le_trans (rebase_cost _ _) (repairs_cost _)) ih)))
      (repairs_cost _)) ?_)
    omega

theorem compile_eval (p : Plan w) (x : Port (Fin (4*w)) → K) :
    value ((compile p).eval x) = p.eval (value x) := by
  induction p with
  | one => rfl
  | join py p px ih =>
    rw [compile,seq_eval,repairs_eval,attach_eval,seq_eval,ih,rebase_eval,repairs_eval,read_value]
    rfl

end ThinMatmul.SignedPacket
