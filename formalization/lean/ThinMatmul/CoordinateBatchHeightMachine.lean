import ThinMatmul.CoordinateBatchHeightOps

/-! # Lifting an entire network to an integer register bank
The old output port remains usable after every call. Thus no extra
copy is needed for gates whose destination is also one of their inputs.
-/
namespace ThinMatmul.CoordinateBatchHeight
open CoordinateBatch (sub zero input_coord)
open Lean.Grind Transpose ScanCircuit GroupedRect Copies
universe w
variable {A : Type w} [CommRing A] {I R O : Type} {a b : Nat}
  (D : Coordinates Int A a)

def Live (B : Checked (b+a) I) (V : (I → Int) → R → A) :=
  ∀ r i, B.Has (fun z => D.coord i (V z r))

variable [DecidableEq R]

theorem update {B : Checked (b+a) I} {V : (I → Int) → R → A} (live : Live D B V)
    (r : R) (Y : (I → Int) → A) {W : Nat}
    (write : B.Builds W (fun C => ∀ i, C.Has (fun z => D.coord i (Y z)))) :
    B.Builds W (fun C => Live D C (fun z => put (V z) r (Y z))) := by
  obtain ⟨C,cost,keep,out⟩ := write
  refine ⟨C,cost,keep,?_⟩
  intro j i
  by_cases eq : j = r
  · simp only [eq,put,ite_true]; exact out i
  · simp only [put,ite_eq_right eq]; exact keep _ (live j i)

theorem gate (constants : ∀ i j k, (D.coord i (D.base j * D.base k)).natAbs ≤ 1)
    (B : Checked (b+a) I) (V : (I → Int) → R → A) (live : Live D B V)
    (g : Gate A R) (ok : Small D [g] b) :
    B.Builds (g.cost*(8*a^2)) (fun C => Live D C (fun z => g.run (V z))) := by
  have le : 8*a ≤ 8*a^2 := Nat.mul_le_mul_left _ (Nat.le_self_pow (by decide : 2 ≠ 0) _)
  cases g with
  | clear r =>
    apply update D live r (fun _ => 0)
    refine ⟨B,Nat.le_add_right ..,B.self,fun i => ?_⟩
    simp only [zero]; exact B.nil
  | scale c r =>
    simp only [Gate.cost,Nat.one_mul]
    exact update D live r _ (scale D constants B (fun z => V z r) c
      (ok _ _ (List.mem_cons_self ..)) (live r))
  | add r s =>
    simp only [Gate.cost,Nat.one_mul]
    apply update D live r (fun z => V z r + V z s)
    obtain ⟨C,h,bc,out⟩ := mix B (fun z i => D.coord i (V z r))
      (fun z i => D.coord i (V z s)) (fun _ => 1) (live r) (live s) (fun _ => Nat.two_pow_pos _)
    refine ⟨C,by omega,bc,fun i => ?_⟩
    simpa only [D.add,Int.one_mul] using out i
  | sub r s =>
    simp only [Gate.cost,Nat.one_mul]
    apply update D live r (fun z => V z r - V z s)
    obtain ⟨C,h,bc,out⟩ := mix B (fun z i => D.coord i (V z r))
      (fun z i => D.coord i (V z s)) (fun _ => -1) (live r) (live s) (fun _ => Nat.two_pow_pos _)
    refine ⟨C,by omega,bc,fun i => ?_⟩
    simpa only [sub,Int.neg_mul,Int.one_mul,Int.sub_eq_add_neg] using out i

theorem program (constants : ∀ i j k, (D.coord i (D.base j * D.base k)).natAbs ≤ 1)
    (B : Checked (b+a) I) (V : (I → Int) → R → A) (live : Live D B V)
    (l : List (Gate A R)) (ok : Small D l b) : B.Builds ((l.map Gate.cost).sum*(8*a^2))
      (fun C => Live D C (fun z => l.foldl Gate.run (V z))) := by
  induction l generalizing B V with
  | nil => exact ⟨B,Nat.le_add_right ..,B.self,live⟩
  | cons g l ih =>
    obtain ⟨C,cost,bc,out⟩ := gate D constants B V live g
      (fun c i hi => ok c i (List.mem_cons.mpr (.inl (List.mem_singleton.mp hi))))
    obtain ⟨E,work,ce,last⟩ := ih C _ out
      (fun c i hi => ok c i (List.mem_cons_of_mem _ hi))
    refine ⟨E,?_,Bank.thenKeep bc ce,last⟩
    rw [List.map_cons,List.sum_cons,Nat.add_mul]
    omega

theorem load (one : ∀ i, (D.coord i 1).natAbs ≤ 1)
    (B : Checked (b+a) I) (V : (I → Int) → R → A) (live : Live D B V)
    (port : ∀ i, B.Has (fun z => z i)) (f : I → R) (l : List I) :
    B.Builds (l.length*(8*a^2))
      (fun C => Live D C (fun z =>
        l.foldl (fun v i => put v (f i) (v (f i) + D.embed (z i))) (V z))) := by
  induction l generalizing B V with
  | nil => exact ⟨B,Nat.le_add_right ..,B.self,live⟩
  | cons j l ih =>
    have step : B.Builds (8*a^2) (fun C => Live D C (fun z =>
        put (V z) (f j) (V z (f j) + D.embed (z j)))) := by
      apply update D live
      obtain ⟨C,h,bc,out⟩ := mix B (fun z i => D.coord i (V z (f j))) (fun z _ => z j)
        (fun i => D.coord i 1) (live (f j)) (fun _ => port j)
        (fun i => Nat.le_trans (one i) (Nat.two_pow_pos _))
      have le := Nat.mul_le_mul_left 8 (Nat.le_self_pow (by decide : 2 ≠ 0) a)
      refine ⟨C,by omega,bc,fun i => ?_⟩
      simp only [D.add,input_coord]
      exact out i
    obtain ⟨C,cost,bc,out⟩ := step
    obtain ⟨E,work,ce,last⟩ := ih C _ out (fun i => bc _ (port i))
    refine ⟨E,?_,Bank.thenKeep bc ce,last⟩
    rw [List.length_cons,Nat.succ_mul]
    omega

/-- Grouped evaluation on embedded integer inputs. The height allowance
is shared by every instruction, with no accumulation across gates. -/
theorem lift [DecidableEq I] (P : Network A I O)
    (constants : ∀ i j k, (D.coord i (D.base j * D.base k)).natAbs ≤ 1)
    (one : ∀ i, (D.coord i 1).natAbs ≤ 1) (ok : Small D P.gates b) :
    ∃ B : Checked (b+a) I, B.N.cost ≤ P.cost*(10*a^2) ∧
      ∀ o i, B.Has (fun z => D.coord i (P.eval (D.embed ∘ z) o)) := by
  letI := P.eqReg
  let B := Checked.start (b+a) P.inputs P.inDistinct
  have init : Live D B (fun _ _ => (0:A) : (I → Int) → P.Reg → A) := by
    intro r i
    simp only [zero]
    exact B.nil
  obtain ⟨C,h,bc,loaded⟩ := load D one B _ init (Bank.initial Int P.inputs P.inDistinct)
    P.input P.inputs.entries
  obtain ⟨E,work,ce,out⟩ := program D constants C _ loaded P.gates ok
  refine ⟨E,?_,fun o i => out (P.output o) i⟩
  have hp := Nat.pow_pos (n := 2) D.pos
  have h₁ := Nat.le_mul_of_pos_right P.inputs.size hp
  have h₂ := Nat.le_mul_of_pos_right (P.gates.map Gate.cost).sum hp
  change C.N.cost ≤ P.inputs.size + P.inputs.size*(8*a^2) at h
  rw [show P.cost = P.inputs.size+(P.gates.map Gate.cost).sum from rfl,Nat.add_mul,Nat.mul_left_comm P.inputs.size,
    Nat.mul_left_comm (P.gates.map Gate.cost).sum]
  rw [Nat.mul_left_comm P.inputs.size] at h
  rw [Nat.mul_left_comm (P.gates.map Gate.cost).sum] at work
  omega

end ThinMatmul.CoordinateBatchHeight
