import StraightPanel
import StraightTensor

namespace ThinMatmul.Straight
open Copies (major minor join_split sum_blocks)
open ScanCircuit (sumOn)
open PacketRecovery (packet_swap)
open PowerFormula
open GroupedRect.Recipe (unpack prepare)
open Panel (number get_number)
open scoped Classical
variable {A Q : Type} {a b k u v t L R D : Nat}

structure Batched (a b k : Nat) (A Q : Type) where
  pool : Schedule A
  wires : Schedule Q
  no_keys : pool.entries.Nodup
  distinct : wires.entries.Nodup
  key : Q → A
  first : Input (Grid a b) → Input A
  right : Input (Grid b k) → Input Q
  out : Input Q → Input (Grid a k)

namespace Batched
variable (F : Batched a b k A Q)

def Correct := ∀ X Y o, F.out (fun q => F.first X (F.key q) * F.right Y q) o = prodAt X Y o

def arrays (u v : Nat) (X : Input (Grid u v × Grid a b)) (p : Grid u v × A) :=
  F.first (fun i => X (p.1,i)) p.2

variable [DecidableEq A] [DecidableEq Q]

def tasks (t : Nat) := Group.panels F.key F.wires.entries F.pool.entries t

def whereAt (ht : 0<t) (q : Q) : Fin (F.tasks t).length :=
  number _ _ (Group.address_mem F.key F.wires.entries ht F.pool.entries q
    (F.wires.covers q) (F.pool.covers _))

theorem task_at (ht : 0<t) (q : Q) :
    (F.tasks t).get (F.whereAt ht q) = Group.address F.key F.wires.entries t q :=
  get_number _ _ _

def send (Y : Input (Fin v × Q)) (i : Fin (F.tasks t).length) (j : Grid v t) :=
  Group.pack F.key F.wires.entries (fun q l => Y (l,q)) ((F.tasks t).get i) j.1 j.2

theorem sent (ht : 0<t) (q : Q) (Y : Input (Fin v × Q)) (j : Fin v) :
    F.send Y (F.whereAt ht q) (j,Group.slot F.key F.wires.entries ht q) = Y (j,q) := by
  unfold send
  rw [task_at]
  exact Group.read_pack _ _ ht _ (F.wires.covers _) (fun z j => Y (j,z)) j

omit [DecidableEq Q] in
theorem send_cost (i : Fin (F.tasks t).length) :
    Can 0 (fun Y : Input (Fin v × Q) => F.send Y i) := by
  intro A r x z h
  refine Spent.pure ?_
  intro j
  simp only [send,Group.pack]
  split <;> first | exact h _ | exact z

omit [DecidableEq A] [DecidableEq Q] in
theorem finish (ok : F.Correct) (decode : Can D F.out)
    (hu : 0 < u) (X : Input (Grid (a*u) (b*v))) (Y : Input (Grid (b*v) k)) (o : Grid (a*u) k) :
    F.out (fun q => sumOn (List.finRange v) (fun j =>
      F.arrays u v (unpack X) ((minor hu o.1,j),F.key q) * F.right (prepare Y j) q))
      (major hu o.1,o.2) = prodAt X Y o := by
  obtain ⟨C,_,e⟩ := Can.compile decode
  unfold Correct at ok
  unfold arrays
  rw [← e,C.total F.wires F.distinct]
  simp only [e,ok,prodAt,prepare,unpack,join_split]
  change sumOn (List.finRange v) (fun j => sumOn (List.finRange b)
    (fun l => X (o.1,Copies.combine l j) * Y (Copies.combine l j,o.2))) = _
  rw [packet_swap]
  exact sum_blocks (fun j => X (o.1,j) * Y (j,o.2))

theorem run (ok : F.Correct) (left : Can L (F.arrays u v)) (right : Can R F.right)
    (decode : Can D F.out) (hu : 0 < u) (ht : 0 < t) (P : MM u v t) (good : P.Correct) :
    ∃ C : MM (a*u) (b*v) k, C.Correct ∧ C.products = (F.tasks t).length*P.products ∧
      C.work ≤ (F.tasks t).length * P.work + L + v*R + u*D := by
  let s := Schedule.fin (F.tasks t).length
  let first := left.route (fun i => (Copies.combine i.2.1 i.1.1,Copies.combine i.2.2 i.1.2)) id
  let X := first.seq ((P.x.can.par s).route (fun j => (j.2,((F.tasks t).get j.1).1)) id)
  let second := (right.par (Schedule.fin v)).route (fun i => (Copies.combine i.2.1 i.1,i.2.2)) id
  let Y := second.seq (P.y.can.box s F.send (send_cost F))
  let read := fun j : Fin u × Q => (F.whereAt ht j.2,j.1,Group.slot F.key F.wires.entries ht j.2)
  let Z := (P.z.can.par s).seq ((decode.par (Schedule.fin u)).route read
    (fun o : Grid (a*u) k => (minor hu o.1,major hu o.1,o.2)))
  have valid : ∀ (x : Input (Grid (a*u) (b*v))) (y : Input (Grid (b*v) k)) (o : Grid (a*u) k),
      F.out (fun q => P.calcZ
        (fun i => F.arrays u v (unpack x) (i,((F.tasks t).get (F.whereAt ht q)).1))
        (F.send (fun l : Fin v × Q => F.right (prepare y l.1) l.2) (F.whereAt ht q))
        (minor hu o.1,Group.slot F.key F.wires.entries ht q)) (major hu o.1,o.2) = prodAt x y o := by
    intro x y o
    refine Eq.trans ?_ (F.finish ok decode hu x y o)
    apply congrArg (fun z => F.out z _)
    funext q
    rw [good]
    apply Panel.total_congr
    intro j _
    rw [sent,task_at]
    rfl
  obtain ⟨C,test,h,w⟩ := package (s.pair P.wires) (Dense.distinct_pair _ _
    (List.nodup_finRange _) P.nd) _ _ _ X Y Z valid
  refine ⟨C,test,h.trans (by simp [s,Bilinear.products]),Nat.le_trans w ?_⟩
  simp only [Schedule.size_pair,s,Schedule.size_fin,Bilinear.work,Bilinear.products,Nat.left_distrib]
  exact Nat.le_of_eq (by ac_rfl)

end Batched
end ThinMatmul.Straight
