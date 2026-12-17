import ThinMatmul.CoordinateBatch
import ThinMatmul.MergeBatchHeight

/-!
# Scalar bounds for the integer register bank

A bank carries the height of every scalar gate, including intermediate
gates. Port changes and grafts preserve the bound. A dense call has
the same bound as the supplied matrix.
-/

namespace ThinMatmul.CoordinateBatchHeight
open Lean.Grind Transpose ScanCircuit GroupedRect Copies
open IntegerGates (Bounded)
universe w
variable {A : Type w} [CommRing A] {a b : Nat} {I R J O : Type}

def Small (D : Coordinates Int A a) (g : List (Gate A R)) (b : Nat) :=
  ∀ c r, Gate.scale c r ∈ g → ∀ i, (D.coord i c).natAbs ≤ 2^b

def Heights {d x y z r e u v : Nat}
    {F : IntegralList.ListForm A (GroupedCopies.Target d x y z) r e}
    (D : Coordinates Int A a) (B : Combine.Batch F u v) (l t o : Nat) :=
  Small D B.first.gates l ∧ Small D B.right.gates t ∧ Small D B.decode.gates o

theorem transpose (D : Coordinates Int A a) (P : Network A I O) (h : Small D P.gates b) :
    Small D P.transpose.gates b := by
  intro c i hi
  obtain ⟨g,hg,eq⟩ := List.mem_map.mp hi
  have mem := List.mem_reverse.mp hg
  cases g <;> simp [Gate.transpose] at eq
  obtain ⟨rfl,rfl⟩ := eq
  exact h _ _ mem

theorem dense [DecidableEq I] [DecidableEq O] (s : Schedule I) (t : Schedule O)
    (hs : s.entries.Nodup) (ht : t.entries.Nodup) (M : O → I → Int)
    (h : ∀ o i, (M o i).natAbs ≤ 2^b) :
    Bounded (Dense.network s t hs ht M).gates b := by
  intro c r hr
  obtain ⟨o,_,row⟩ := List.mem_flatMap.mp hr
  obtain ⟨i,_,k⟩ := List.mem_flatMap.mp row
  change Gate.scale c r ∈ [Gate.clear Dense.tmp, Gate.add Dense.tmp (Dense.src i),
      Gate.scale (M o i) Dense.tmp, Gate.add (Dense.dst o) Dense.tmp] at k
  rcases List.mem_cons.mp k with h0|k
  · contradiction
  rcases List.mem_cons.mp k with h1|k
  · contradiction
  rcases List.mem_cons.mp k with h2|k
  · cases h2; exact h o i
  cases List.mem_singleton.mp k

structure Checked (b : Nat) (I : Type) extends Bank Int I where
  clean : Bounded toBank.N.gates b

namespace Checked
variable (B C : Checked b I)

def Builds (W : Nat) (P : Checked b I → Prop) :=
  ∃ C : Checked b I, C.N.cost ≤ B.N.cost + W ∧ B.Keeps C.toBank ∧ P C

theorem call (D : Network Int J O) (X : (I → Int) → J → Int)
    (ins : ∀ j, B.Has (fun x => X x j)) (safe : Bounded D.gates b) :
    B.Builds D.cost (fun C => ∀ o, C.Has (fun x => D.eval (X x) o)) := by
  let f := fun j => Classical.choose (ins j)
  obtain ⟨z,hz⟩ := B.zero
  let C : Checked b I := ⟨⟨_,Bank.graft B.N D f,⟨.inl z,fun x =>
      (Bank.old ..).trans (hz x)⟩⟩,MergeBatchHeight.graft _ _ _ B.clean safe⟩
  refine ⟨C,Nat.le_of_eq (Bank.graft_cost ..),?_,?_⟩
  · rintro g ⟨o,ho⟩
    exact ⟨.inl o,fun x => (Bank.old ..).trans (ho x)⟩
  · intro o
    refine ⟨.inr o,fun x => (Bank.fresh ..).trans ?_⟩
    exact congrArg (fun y => D.eval y o) (funext fun j => Classical.choose_spec (ins j) x)

theorem repeatCalls (l : List J) (W : Nat) (Y : (I → Int) → J → O → Int)
    (one : ∀ j ∈ l, ∀ C : Checked b I, B.Keeps C.toBank → C.Builds (2*W)
      (fun D => ∀ o, D.Has (fun x => Y x j o))) :
    B.Builds (2*(l.length*W))
      (fun D => ∀ j ∈ l, ∀ o, D.Has (fun x => Y x j o)) := by
  induction l generalizing B with
  | nil => exact ⟨B,by simp,B.self,by simp⟩
  | cons j l ih =>
    obtain ⟨C,h,bc,out⟩ := one j List.mem_cons_self B B.self
    obtain ⟨D,g,cd,tail⟩ := ih C (fun i hi E ce =>
      one i (List.mem_cons_of_mem _ hi) E (Bank.thenKeep bc ce))
    refine ⟨D,?_,Bank.thenKeep bc cd,?_⟩
    · rw [List.length_cons,Nat.succ_mul l.length,Nat.mul_add]; omega
    · intro i hi o
      rcases List.mem_cons.mp hi with eq | mem
      · subst i; exact cd _ (out o)
      · exact tail i mem o

def start [DecidableEq I] (b : Nat) (s : Schedule I) (nd : s.entries.Nodup) :
    Checked b I := ⟨Bank.start Int s nd,fun _ _ h => False.elim (List.not_mem_nil h)⟩

end Checked

end ThinMatmul.CoordinateBatchHeight
