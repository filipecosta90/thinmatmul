import ThinMatmul.RecursivePacket
import ThinMatmul.PacketRecovery

/-!
# Compile the recursive code into a shared Adder

A circuit can use previous wires, including zero, as its inputs. Renaming
an input to zero can only save gates. The bind operation keeps the original
inputs live, so the middle block of the recursive code is computed once.
-/

namespace ThinMatmul.RecursivePacket
open Lean.Grind ThinMatmul.PacketRecovery
universe u

namespace Compile
variable {J I O P R : Type} {K : Type u} [CommRing K]

def route (r : J → Option I) (x : I → K) : J → K :=
  fun j => (r j).elim 0 x

def rebase {J I : Type} (r : J → Option I) (c : Adder O J) : Adder O I :=
  match c with
  | .finish out => .finish (fun o => (out o).bind r)
  | .step a b next =>
    match r a, r b with
    | none, v => rebase (fun j => j.elim v r) next
    | some a, none => rebase (fun j => j.elim (some a) r) next
    | some a, some b =>
      .step a b (rebase (fun j => j.elim (some none) (fun i => (r i).map some)) next)

theorem rebase_cost (r : J → Option I) (c : Adder O J) : (rebase r c).cost ≤ c.cost := by
  induction c generalizing I with
  | finish out => simp [rebase, Adder.cost]
  | step a b next ih =>
    rw [rebase, Adder.cost]
    split
    · exact Nat.le_trans (ih _) (by omega)
    · exact Nat.le_trans (ih _) (by omega)
    · exact Nat.add_le_add_left (ih _) _

theorem rebase_eval (r : J → Option I) (c : Adder O J) (x : I → K) :
    (rebase r c).eval x = c.eval (route r x) := by
  induction c generalizing I with
  | finish out =>
    funext o
    simp only [rebase, Adder.eval]
    cases out o <;> rfl
  | step a b next ih =>
    rw [rebase, Adder.eval]
    split
    · rename_i ha
      rw [ih]
      congr 1
      funext j
      cases j <;> simp [route, Adder.push, ha, AddCommMonoid.zero_add]
    · rename_i _ ha hb
      rw [ih]
      congr 1
      funext j
      cases j <;> simp [route, Adder.push, ha, hb, AddCommMonoid.add_zero]
    · rename_i _ _ ha hb
      rw [Adder.eval, ih]
      congr 1
      funext j
      cases j with
      | none => simp [route, Adder.push, ha, hb]
      | some i =>
        simp only [route, Adder.push, Option.elim_some]
        cases r i <;> rfl

def bind {I : Type} (keep : R → I) (c : Adder O I) (d : Adder P (R ⊕ O)) : Adder P I :=
  match c with
  | .finish out => rebase (Sum.elim (some ∘ keep) out) d
  | .step a b next => .step a b (bind (some ∘ keep) next d)

theorem bind_cost (keep : R → I) (c : Adder O I) (d : Adder P (R ⊕ O)) :
    (bind keep c d).cost ≤ c.cost + d.cost := by
  induction c with
  | finish out =>
    simp only [bind, Adder.cost, Nat.zero_add]
    exact rebase_cost _ _
  | step a b next ih =>
    simp only [bind, Adder.cost, Nat.add_assoc]
    exact Nat.add_le_add_left (ih _) _

theorem bind_eval (keep : R → I) (c : Adder O I) (d : Adder P (R ⊕ O)) (x : I → K) :
    (bind keep c d).eval x = d.eval (Sum.elim (x ∘ keep) (c.eval x)) := by
  induction c with
  | finish out =>
    rw [bind, rebase_eval]
    congr 1
    funext i
    cases i <;> rfl
  | step a b next ih =>
    rw [bind, Adder.eval, ih, Adder.eval]
    rfl

def tap (c : Adder O I) : Adder (I ⊕ O) I := bind id c (.finish some)

theorem tap_cost (c : Adder O I) : (tap c).cost ≤ c.cost :=
  bind_cost _ _ _

theorem tap_eval (c : Adder O I) (x : I → K) :
    (tap c).eval x = Sum.elim x (c.eval x) := by
  rw [tap, bind_eval]
  rfl

def seq (c : Adder O I) (d : Adder P O) : Adder P I :=
  bind (id : I → I) c (rebase (some ∘ Sum.inr) d)

theorem seq_cost (c : Adder O I) (d : Adder P O) :
    (seq c d).cost ≤ c.cost + d.cost :=
  Nat.le_trans (bind_cost _ _ _) (Nat.add_le_add_left (rebase_cost _ _) _)

theorem seq_eval (c : Adder O I) (d : Adder P O) (x : I → K) :
    (seq c d).eval x = d.eval (c.eval x) := by
  rw [seq, bind_eval, rebase_eval]
  rfl

def rewire (c : Adder O I) (pick : P → O) : Adder P I :=
  seq c (.finish (some ∘ pick))

theorem rewire_cost (c : Adder O I) (pick : P → O) : (rewire c pick).cost ≤ c.cost :=
  seq_cost _ _

theorem rewire_eval (c : Adder O I) (pick : P → O) (x : I → K) :
    (rewire c pick).eval x = c.eval x ∘ pick := by
  rw [rewire, seq_eval]
  rfl

def pair (c : Adder O I) (d : Adder P I) : Adder (O ⊕ P) I :=
  bind id c (rewire (tap (rebase (some ∘ Sum.inl) d))
    (Sum.elim (Sum.inl ∘ Sum.inr) Sum.inr))

theorem pair_cost (c : Adder O I) (d : Adder P I) :
    (pair c d).cost ≤ c.cost + d.cost :=
  Nat.le_trans (bind_cost _ _ _) (Nat.add_le_add_left
    (Nat.le_trans (rewire_cost _ _) (Nat.le_trans (tap_cost _) (rebase_cost _ _))) _)

theorem pair_eval (c : Adder O I) (d : Adder P I) (x : I → K) :
    (pair c d).eval x = Sum.elim (c.eval x) (d.eval x) := by
  rw [pair, bind_eval, rewire_eval, tap_eval, rebase_eval]
  funext i
  cases i <;> rfl

def row : List I → Adder Unit I
  | [] => .finish (fun _ => none)
  | i :: l => bind id (row l)
      (.step (Sum.inl i) (Sum.inr ()) (.finish (fun _ => some none)))

theorem row_cost (l : List I) : (row l).cost ≤ l.length := by
  induction l with
  | nil => exact Nat.le_refl _
  | cons i l ih =>
    rw [row]
    refine Nat.le_trans (bind_cost _ _ _) ?_
    simp only [Adder.cost, List.length_cons]
    omega

theorem row_eval (l : List I) (x : I → K) : (row l).eval x () = (l.map x).sum := by
  induction l with
  | nil => rfl
  | cons i l ih =>
    rw [row, bind_eval, List.map_cons, List.sum_cons, ← ih]
    rfl

def graph [DecidableEq O] (A : O → List I) : List O → Adder O I
  | [] => .finish (fun _ => none)
  | o :: l => rewire (pair (row (A o)) (graph A l))
      (fun j => if j = o then Sum.inl () else Sum.inr j)

theorem graph_cost [DecidableEq O] (A : O → List I) (l : List O) :
    (graph A l).cost ≤ (l.map fun i => (A i).length).sum := by
  induction l with
  | nil => exact Nat.le_refl _
  | cons o l ih =>
    rw [graph, List.map_cons, List.sum_cons]
    exact Nat.le_trans (rewire_cost _ _)
      (Nat.le_trans (pair_cost _ _) (Nat.add_le_add (row_cost _) ih))

theorem graph_eval [DecidableEq O] (A : O → List I) (l : List O) (x : I → K)
    (o : O) (h : o ∈ l) : (graph A l).eval x o = ((A o).map x).sum := by
  induction l with
  | nil => simp at h
  | cons j l ih =>
    rw [graph, rewire_eval, pair_eval, Function.comp_apply]
    split
    · rename_i he; subst j; exact row_eval _ _
    · rename_i he; exact ih (by simpa [he] using h)

theorem graph_fin {m : Nat} (A : Fin m → List I) (x : I → K) :
    (graph A (List.finRange m)).eval x = checkSum A x :=
  funext fun i => graph_eval A (List.finRange m) x i (List.mem_finRange _)

end Compile

open Compile
variable {n w : Nat} {K : Type u} [CommRing K]

def positions (n : Nat) : Fin (4*(2*n)) → (Fin (2*n) ⊕ (Fin (4*n) ⊕ Fin (2*n))) :=
  stitch Sum.inl (Sum.inr ∘ Sum.inl) (Sum.inr ∘ Sum.inr)

omit [CommRing K] in
theorem arrange (x : Fin (2*n) → K) (y : Fin (4*n) → K) (z : Fin (2*n) → K) :
    Sum.elim x (Sum.elim y z) ∘ positions n = stitch x y z := by
  funext i
  simp only [positions, stitch, Function.comp_apply]
  split <;> first | rfl | (split <;> rfl)

/-- A single addition circuit computes the codeword, independently of K. -/
def Code.compile : {w : Nat} → Code w → Adder (Fin (4*w)) (Fin w)
  | _, .one => .finish (fun _ => some 0)
  | _, @Code.join n c A B _ _ =>
    let getY := seq (graph A (List.finRange n)) c.compile
    let getYZ := seq getY (tap (graph B (List.finRange (2*n))))
    rewire (tap getYZ) (positions n)

theorem Code.compile_cost (c : Code w) : c.compile.cost ≤ c.additions := by
  induction c with
  | one => decide
  | join inner A B _ _ ih =>
    rw [compile, additions]
    refine Nat.le_trans (rewire_cost _ _) (Nat.le_trans (tap_cost _) ?_)
    exact Nat.le_trans (seq_cost _ _) (Nat.add_le_add
      (Nat.le_trans (seq_cost _ _) (Nat.add_le_add (graph_cost _ _) ih))
      (Nat.le_trans (tap_cost _) (graph_cost _ _)))

theorem Code.compile_eval (c : Code w) (x : Fin w → K) : c.compile.eval x = c.encode x := by
  induction c with
  | one => rfl
  | join inner A B _ _ ih =>
    rw [compile, encode]
    simp only [rewire_eval, tap_eval, seq_eval, graph_fin, ih, arrange]

end ThinMatmul.RecursivePacket
