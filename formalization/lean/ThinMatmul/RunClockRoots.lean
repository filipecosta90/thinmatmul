import ThinMatmul.ReaderPolicyRoomAll
import ThinMatmul.SingleRunThree
import ThinMatmul.PackedLinkNatural

/-!
# Moving a fixed population of numbered roots

A move decreases the first leg and takes one batch from each other
leg. Only exchanges move an output to the first leg. The new counts
depend on the old counts and the two batch sizes alone. The lists
of actual roots depend on the ranks and are kept in numerical order.
-/
namespace ThinMatmul.RunClock
open PackedHistory
variable {s : Nat} {b : Batch}

structure Counts where
  x : Nat
  y : Nat
  z : Nat

structure State (s : Nat) (c : Counts) where
  x : List (Fin s)
  y : List (Fin s)
  z : List (Fin s)
  lx : x.length = c.x
  ly : y.length = c.y
  lz : z.length = c.z
  perm : (x ++ (y ++ z)).Perm (List.finRange s)

def start (s : Nat) : State s ⟨s,0,0⟩ :=
  ⟨List.finRange s,[],[],List.length_finRange,rfl,rfl,by simp⟩

variable {c : Counts} (w : State s c)

def Counts.turn (c : Counts) : Counts := ⟨c.y,c.x,c.z⟩
def Counts.side (c : Counts) (j : Bool) : Counts := if j then ⟨c.x,c.z,c.y⟩ else c

def State.turn : State s c.turn where
  x := w.y
  y := w.x
  z := w.z
  lx := w.ly
  ly := w.lx
  lz := w.lz
  perm := by
    rw [← List.append_assoc]
    refine (List.perm_append_comm.append_right w.z).trans ?_
    rw [List.append_assoc]
    exact w.perm

def State.side (j : Bool) : State s (c.side j) :=
  match j with
  | false => w
  | true => ⟨w.x,w.z,w.y,w.lx,w.lz,w.ly,(List.perm_append_comm.append_left w.x).trans w.perm⟩

theorem State.disjoint : w.x.Nodup ∧ w.y.Nodup ∧ w.z.Nodup ∧
    ∀ i, (i ∈ w.x ∨ i ∈ w.y ∨ i ∈ w.z) ∧
      (i ∈ w.x → i ∉ w.y ∧ i ∉ w.z) ∧ (i ∈ w.y → i ∉ w.z) := by
  obtain ⟨x,yz,h⟩ := List.nodup_append.mp (w.perm.symm.nodup (List.nodup_finRange _))
  obtain ⟨y,z,g⟩ := List.nodup_append.mp yz
  refine ⟨x,y,z,fun i => ?_⟩
  have all := w.perm.symm.subset (List.mem_finRange i)
  simp only [List.mem_append] at all
  exact ⟨all,fun m => ⟨fun n => h i m i (List.mem_append_left _ n) rfl,
    fun n => h i m i (List.mem_append_right _ n) rfl⟩,fun n r => g i n i r rfl⟩

structure Rule where
  number : Nat → Nat
  fit : ∀ a, number a ≤ a
  heldY : Fin 3
  heldZ : Fin 3

def Rule.Y (f : Rule) (c : Counts) : Batch := ⟨c.y,f.number c.y,f.fit _,f.heldY⟩
def Rule.Z (f : Rule) (c : Counts) : Batch := ⟨c.z,f.number c.z,f.fit _,f.heldZ⟩
def Rule.step (f : Rule) (c : Counts) : Counts :=
  ⟨c.x+(f.number c.y+f.number c.z), c.y-f.number c.y, c.z-f.number c.z⟩

def State.left (f : Rule) : Active (Fin s) (f.Y c) := ⟨w.y,w.disjoint.2.1,w.ly⟩
def State.right (f : Rule) : Active (Fin s) (f.Z c) := ⟨w.z,w.disjoint.2.2.1,w.lz⟩

def stay (A : Active (Fin s) b) (r : Rank b) :=
  A.roots.filter fun i => !decide (i ∈ A.exchange r)

theorem remain (A : Active (Fin s) b) (r : Rank b) :
    (A.exchange r ++ stay A r).Perm A.roots := by
  have eq := ReaderPolicy.filter_exchange A r (fun i => decide (i ∈ A.exchange r))
    (fun _ _ => by simp)
  have h := List.filter_append_perm (fun i => decide (i ∈ A.exchange r)) A.roots
  rw [eq] at h
  exact h

theorem stay_length (A : Active (Fin s) b) (r : Rank b) :
    (stay A r).length = b.s-b.k := by
  have h := (remain A r).length_eq
  rw [List.length_append,(A.legal r).2,A.size] at h
  omega

private theorem collect {I : Type} {y z a b c d : List I} (x : List I)
    (u : (a++b).Perm y) (v : (c++d).Perm z) :
    ((x++(a++c))++(b++d)).Perm (x++(y++z)) := by
  rw [List.append_assoc,List.append_assoc]
  refine List.Perm.append_left _ (List.Perm.trans ?_ (u.append v))
  rw [List.append_assoc,← List.append_assoc c b,← List.append_assoc b c]
  exact (List.perm_append_comm.append_right _).append_left _

def State.move (f : Rule) (i : Rank (f.Y c)) (j : Rank (f.Z c)) : State s (f.step c) :=
  let A := w.left f
  let B := w.right f
  let x := w.x ++ (A.exchange i ++ B.exchange j)
  ⟨x.mergeSort (fun i j => decide (i ≤ j)),stay A i,stay B j,
    by rw [List.length_mergeSort]; unfold x
       rw [List.length_append,List.length_append,w.lx,(A.legal i).2,(B.legal j).2]; rfl,
    stay_length _ _,stay_length _ _,
    ((List.mergeSort_perm x _).append_right _).trans
      ((collect w.x (remain A i) (remain B j)).trans w.perm)⟩

theorem State.new_output (f : Rule) (i : Rank (f.Y c)) (j : Rank (f.Z c)) (r : Fin s) :
    r ∈ (w.move f i j).x ↔ r ∈ w.x ∨
      r ∈ (w.left f).exchange i ∨ r ∈ (w.right f).exchange j := by
  simp only [move,List.mem_mergeSort,List.mem_append]

end ThinMatmul.RunClock
