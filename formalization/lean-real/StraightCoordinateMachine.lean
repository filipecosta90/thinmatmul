import StraightCoordinate

namespace ThinMatmul.BatchBuilder.Cells
open Lean.Grind Transpose GroupedRect IntegerGates MultiTensor ScanCircuit Copies
open CoordinateBatchHeight (dense coefficient Small)
universe w
variable {I R O : Type} {a b : Nat} {A : Type w} [CommRing A] (D : Coordinates Int A a)

def mult (c : A) : Network Int (Fin a) (Fin a) :=
  Dense.network (Schedule.fin a) (Schedule.fin a)
    (List.nodup_finRange _) (List.nodup_finRange _) (fun i j => D.coord i (c * D.base j))

variable [DecidableEq R]

def write (B : Cells I R a) : Gate A R → Cells I R a
  | .clear r => { B with row := put B.row r (fun _ => B.zero) }
  | .scale c r => B.record r (mult D c) (B.row r)
  | .add r s => B.combine r (B.row s) (fun _ => 1)
  | .sub r s => B.combine r (B.row s) (fun _ => -1)

theorem write_eval {B : Cells I R a} {V : (I → Int) → R → A}
    (h : Represents D B V) (g : Gate A R) :
    Represents D (write D B g) (fun z => g.run (V z)) := by
  cases g with
  | clear r =>
    refine ⟨h.1,h.2.1,?_⟩
    intro z s i
    by_cases e : s = r
    · simp only [write,Gate.run,put,ite_eq_left e,h.2.1,CoordinateBatch.zero]
    simp only [write,Gate.run,put,ite_eq_right e,h.2.2]
  | scale c r =>
    refine record_spec D B h r _ _ (fun z => c * V z r) ?_
    intro z i
    have e : B.N.eval z ∘ B.row r = fun j => D.coord j (V z r) := funext (h.2.2 z r)
    rw [e,mult]
    erw [Dense.correct,CoordinateBatch.shift]
    rfl
  | add r s =>
    refine combine_spec D B h r _ _ (fun z => V z r + V z s) ?_
    intro z i
    rw [h.2.2,Int.one_mul,D.add]
  | sub r s =>
    refine combine_spec D B h r _ _ (fun z => V z r - V z s) ?_
    intro z i
    rw [h.2.2,Int.neg_mul,Int.one_mul,CoordinateBatch.sub,Int.sub_eq_add_neg]

variable (constants : ∀ i j k, (D.coord i (D.base j * D.base k)).natAbs ≤ 1)
    (one : ∀ i, (D.coord i 1).natAbs ≤ 1)

include constants in
theorem write_cost {B : Cells I R a} (h : Bounded B.N.gates (b+a)) (g : Gate A R)
    (small : Small D [g] b) : let E := write D B g
    Bounded E.N.gates (b+a) ∧ E.N.cost ≤ B.N.cost + g.cost*(8*a^2) := by
  cases g with
  | clear r => exact ⟨h,Nat.le_add_right ..⟩
  | add r s | sub r s =>
    simp only [write,Gate.cost,Nat.one_mul]
    exact combine_cost B h _ _ _ (fun _ => Nat.two_pow_pos _)
  | scale c r =>
    have hc := coefficient D constants c (small c r List.mem_cons_self)
    simp only [write,Gate.cost,Nat.one_mul,record]
    refine ⟨MergeBatchHeight.graft _ _ _ h (dense _ _ _ _ _ hc),?_⟩
    rw [Bank.graft_cost]
    apply Nat.add_le_add_left
    unfold mult
    erw [Dense.cost,Schedule.size_fin]
    have h := Nat.le_self_pow (by decide : 2 ≠ 0) a
    rw [Nat.pow_two] at *
    grind

theorem program_eval {B : Cells I R a} {V : (I → Int) → R → A}
    (h : Represents D B V) (gs : List (Gate A R)) :
    Represents D (gs.foldl (write D) B) (fun z => gs.foldl Gate.run (V z)) := by
  induction gs generalizing B V with
  | nil => exact h
  | cons g gs ih => exact ih (write_eval D h g)

include constants in
theorem program_cost {B : Cells I R a} (h : Bounded B.N.gates (b+a)) (gs : List (Gate A R))
    (small : Small D gs b) : let E := gs.foldl (write D) B
    Bounded E.N.gates (b+a) ∧ E.N.cost ≤ B.N.cost + (gs.map Gate.cost).sum*(8*a^2) := by
  induction gs generalizing B with
  | nil => exact ⟨h,Nat.le_add_right ..⟩
  | cons g gs ih =>
    obtain ⟨safe,cost⟩ := write_cost D constants h g
      (fun c i hi => small c i (List.mem_cons.mpr (.inl (List.mem_singleton.mp hi))))
    obtain ⟨good,bill⟩ := ih safe (fun c i hi => small c i (List.mem_cons_of_mem g hi))
    refine ⟨good,Nat.le_trans bill ?_⟩
    rw [List.map_cons,List.sum_cons,Nat.add_mul]
    omega

def inject (f : I → R) (B : Cells I R a) (k : I) :=
  B.combine (f k) (fun _ => B.source k) (fun i => D.coord i 1)

theorem inject_eval (f : I → R) {B : Cells I R a} {V : (I → Int) → R → A}
    (h : Represents D B V) (l : List I) :
    Represents D (l.foldl (inject D f) B)
      (fun z => l.foldl (fun v i => put v (f i) (v (f i) + D.embed (z i))) (V z)) := by
  induction l generalizing B V with
  | nil => exact h
  | cons i l ih =>
    refine ih (combine_spec D B h (f i) _ _ (fun z => V z (f i) + D.embed (z i)) ?_)
    intro z k
    simp only [D.add,CoordinateBatch.input_coord]
    rw [← Function.comp_apply (f:=B.N.eval z) (g:=B.source),h.1]

include one in
theorem inject_cost (f : I → R) {B : Cells I R a} (h : Bounded B.N.gates (b+a)) (l : List I) :
    let E := l.foldl (inject D f) B
    Bounded E.N.gates (b+a) ∧ E.N.cost ≤ B.N.cost + l.length*(8*a^2) := by
  induction l generalizing B with
  | nil => exact ⟨h,Nat.le_add_right ..⟩
  | cons i l ih =>
    obtain ⟨safe,cost⟩ := combine_cost B h (f i) (fun _ => B.source i) (fun j => D.coord j 1)
      (fun j => Nat.le_trans (one j) (Nat.two_pow_pos _))
    obtain ⟨good,bill⟩ := ih safe
    refine ⟨good,Nat.le_trans bill ?_⟩
    rw [List.length_cons,Nat.succ_mul l.length]
    omega

variable [DecidableEq I] (P : Network A I O)

def lift : Cells I P.Reg a :=
  letI := P.eqReg
  P.gates.foldl (write D)
    (P.inputs.entries.foldl (inject D P.input) (init P.inputs P.inDistinct))

theorem lift_eval :
    ∀ x o i, (lift D P).N.eval x ((lift D P).row (P.output o) i) =
      D.coord i (P.eval (D.embed ∘ x) o) := by
  letI := P.eqReg
  have init := init_spec (R:=P.Reg) D P.inputs P.inDistinct
  have inEq := inject_eval D P.input init P.inputs.entries
  exact fun x o i => (program_eval D inEq P.gates).2.2 x (P.output o) i

include constants one in
theorem lift_cost (ok : Small D P.gates b) :
    Bounded (lift D P).N.gates (b+a) ∧ (lift D P).N.cost ≤ P.cost*(10*a^2) := by
  letI := P.eqReg
  have clean : Bounded (init (R:=P.Reg) (a:=a) P.inputs P.inDistinct).N.gates (b+a) :=
    fun _ _ hi => False.elim (List.not_mem_nil hi)
  obtain ⟨safe,h⟩ := inject_cost D one P.input clean P.inputs.entries
  obtain ⟨good,work⟩ := program_cost D constants safe P.gates ok
  refine ⟨good,Nat.le_trans work ?_⟩
  have hp := Nat.pow_pos (n := 2) D.pos
  have h₁ := Nat.le_mul_of_pos_right P.inputs.size hp
  have h₂ := Nat.le_mul_of_pos_right (P.gates.map Gate.cost).sum hp
  refine Nat.le_trans (Nat.add_le_add_right h _) ?_
  change P.inputs.size + P.inputs.size*(8*a^2) + _ ≤ _
  rw [show P.cost = P.inputs.size+(P.gates.map Gate.cost).sum from rfl,Nat.add_mul]
  grind

end ThinMatmul.BatchBuilder.Cells
