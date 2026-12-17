import ResidueSelectAxis

/-! Assemble one ordered list of symbolic step functions. In the swap
blocks the sign is the parity of the participating left endpoints.
Within each shear the innermost axis acts first. -/
set_option autoImplicit false
set_option maxHeartbeats 1000000
set_option maxRecDepth 6000
namespace ThinMatmul.IntegralAlgebra.Modular.Expr.Select
open Initial Layer SpareCopies
open Initial.Replay (Decisions)
attribute [local instance] Lean.Grind.Semiring.natCast
variable {M h P : ℕ} {hm : 0 < M} {S T : Type}
abbrev Axes (hm : 0 < M) := List (Factor (K hm))
abbrev Moves (M : ℕ) (S : Type) := List (S → Wires M S)
variable {l : Axes hm}

def Ready (l : Axes hm) : Prop := ∀ a ∈ l, ∃ v : Part M, a = (digit hm v).factor

def Follows (hm : 0 < M) (h : ℕ) (fs : Moves M S) (gs : List (Step (K hm) S P)) :=
  List.Forall₂ (fun f g => ∀ i, Matches hm h (f i) (g i)) fs gs

theorem Follows.append {fs xs : Moves M S} {gs ys : List (Step (K hm) S P)}
    (a : Follows hm h fs gs) (b : Follows hm h xs ys) :
    Follows hm h (fs++xs) (gs++ys) := by
  induction a with
  | nil => exact b
  | cons g _ ih => exact .cons g ih

def inner (u : T → Wires M T) (y : S × T) := rename (fun i => (y.1,i)) (u y.2)
def outer (u : S → Wires M S) (y : S × T) := rename (fun i => (i,y.2)) (u y.1)

theorem Follows.inner {fs : Moves M T} {gs : List (Step (K hm) T P)}
    (a : Follows hm h fs gs) :
    Follows hm h (fs.map (Select.inner (S:=S))) (gs.map (Full.inner (S:=S))) := by
  induction a with
  | nil => exact .nil
  | cons e _ ih => exact .cons (fun z => (e z.2).map _) ih

def shear (h p : ℕ) (dir : Bool) {l : Axes hm} (u : Decisions l) :
    Moves M (cells (h+1) l) := by
  match u with
  | .nil => exact []
  | @Decisions.cons _ _ a l e rest =>
    letI := e
    exact (shear h p dir rest).map inner ++ [outer (axis hm h p dir a.rows)]

theorem shear_ok (h p : ℕ) (dir : Bool) (u : Decisions l)
    (small : ∀ a ∈ l, a.rows.size ≤ P) (ok : Ready l) :
    Follows hm h (shear h p dir u) (Initial.Replay.run h p 1 dir u small).steps := by
  induction u with
  | nil => exact .nil
  | @cons a l e rest ih =>
    let := e
    have tail := ih (fun b hb => small b (List.mem_cons_of_mem _ hb))
      (fun b hb => ok b (List.mem_cons_of_mem _ hb))
    rw [shear,Initial.Replay.run]
    refine Follows.append tail.inner (.cons (fun z => ?_) .nil)
    exact (channel_ok hm h p dir a _ (ok a List.mem_cons_self) z.1).map _

def exchange (h p : ℕ) : (l : Axes hm) → cells (h+1) l → cells (h+1) l × Bool
  | [], _ => ((),false)
  | _::l,z =>
    let w := exchange h p l z.2
    (((partner p z.1.1,z.1.2),w.1),if left p z.1.1 then !w.2 else w.2)

theorem exchange_eq (h p : ℕ) (l : Axes hm) (z : cells (h+1) l) :
    Wire.swaps h p l z =
      some ((exchange h p l z).1, if (exchange h p l z).2 then -1 else 1) := by
  induction l with
  | nil => rfl
  | cons a l ih =>
    change Wire.product (Wire.swapWire p) (Wire.swaps h p l) z = _
    simp only [Wire.product,Wire.swapWire,ih,exchange]
    have aux {R : Type} [Lean.Grind.CommRing R] : - -(1:R) = 1 := by grind
    by_cases e : left p z.1.1 <;> by_cases f : (exchange h p l z.2).2 = true <;>
      simp [e,f,Lean.Grind.Ring.neg_mul,Lean.Grind.Semiring.one_mul,aux] <;> rfl

def permute (h p : ℕ) (l : Axes hm) (z : cells (h+1) l) : Wires M (cells (h+1) l) :=
  let w := exchange h p l z
  [(w.1,if w.2 then .neg (ident M h) else ident M h)]

theorem permute_ok (h p : ℕ) (l : Axes hm) :
    Follows hm h [permute h p l]
      (Wire.block (A:=ℚ) (P:=P) fieldBias (Wire.swaps h p l)).steps := by
  refine .cons (fun z => ?_) .nil
  let r := (Wire.swaps h p l z).getD (z,(0:K hm))
  change Matches hm h (permute h p l z) (Row.single (P:=P) r.1 r.2)
  dsimp only [r,permute]
  rw [exchange_eq]
  cases (exchange h p l z).2
  · exact .cons ⟨rfl,one hm h⟩ .nil
  · exact .cons ⟨rfl,opposite (ident_ok ..) (Light.unit ..)⟩ .nil

def phase (h p : ℕ) (u : Decisions l) : Moves M (cells (h+1) l) :=
  [permute h p l] ++ shear h p true u ++ shear h p false u ++ shear h p true u

def program (h : ℕ) (u : Decisions l) : Moves M (cells (h+1) l) :=
  phase h 0 u ++ phase h 1 u

theorem phase_ok (h p : ℕ) (u : Decisions l)
    (small : ∀ a ∈ l, a.rows.size ≤ P) (ok : Ready l) :
    Follows hm h (phase h p u) (Program.steps (Initial.Replay.matching h p 1 u small)) := by
  have a := shear_ok h p true u small ok
  have b := shear_ok h p false u small ok
  have all := (((permute_ok (P:=P) h p l).append a).append b).append a
  unfold phase
  simp only [Program.steps,Initial.Replay.matching,List.flatMap_cons,List.flatMap_nil,
    List.append_nil]
  simpa only [List.append_assoc] using all

theorem program_ok (h : ℕ) (u : Decisions l) (small : ∀ a ∈ l, a.rows.size ≤ P)
    (ok : Ready l) :
    Follows hm h (program h u) (Program.steps (Initial.Replay.eight h 1 u small)) := by
  unfold program Program.steps Initial.Replay.eight
  rw [List.flatMap_append]
  exact (phase_ok h 0 u small ok).append (phase_ok h 1 u small ok)

end ThinMatmul.IntegralAlgebra.Modular.Expr.Select
