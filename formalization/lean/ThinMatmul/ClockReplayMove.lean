import ThinMatmul.ClockFork
import ThinMatmul.ClockPair

/-!
# A clock move on the numbered roots

Label every physical position by its current shape. The two batches
touch disjoint lists of roots. An exchange puts that position in X,
and an ordinary choice keeps the old output leg. These statements
hold for every possible pair of ranks.
-/
namespace ThinMatmul.ClockPlan
open PackedBranch MultiState RunClock
open PackedHistory (Policy Rank)
variable {s x y z h m : Nat} {c : Counts} {w : State s c} {i q : Bool}
    {F G : Shapes s} {f : Shape → Shape} {r : Rule} {l : List Job}

structure At (F : Shapes s) (w : State s c) (x y z : Nat) (f : Shape → Shape := id) : Prop where
  X : ∀ t ∈ w.x, F t = f (rootX y z)
  Y : ∀ t ∈ w.y, F t = f (rootY x z)
  Z : ∀ t ∈ w.z, F t = f (rootZ x y)

theorem At.permutation (v : At F w x y z f) :
    (List.ofFn F).Perm (roots c x y z f) := by
  have same (l : List (Fin s)) (a : Shape) (e : ∀ t ∈ l, F t = a) :
      l.map F = List.replicate l.length a := by
    rw [List.map_congr_left (g:=fun _ => a) e,List.map_const']
  have e := w.perm.symm.map F
  rw [list_of_range,List.map_append,List.map_append,same _ _ v.X,same _ _ v.Y,
    same _ _ v.Z,w.lx,w.ly,w.lz,← List.append_assoc] at e
  exact e

theorem at_side (i : Bool) :
    At F w x (if i then z else y) (if i then y else z) ↔
      At F (w.side i) x y z (view i false) := by
  cases i
  · exact Iff.rfl
  · have ex : view true false (rootX y z) = rootX z y := by
      simp [view,Shape.reflect,rootX,Nat.add_comm z y]
    constructor
    · intro e
      exact ⟨by rw [ex]; exact e.X,e.Z,e.Y⟩
    · intro e
      exact ⟨fun t h => (e.X t h).trans ex,e.Z,e.Y⟩

theorem at_turn (i : Bool) :
    At F w x y z (view i false) ↔ At F w.turn y x z (view i true) := by
  have ex : view i true (rootY y z) = view i false (rootX y z) := rfl
  have ey : view i true (rootX x z) = view i false (rootY x z) := rfl
  have ez : view i true (rootZ y x) = view i false (rootZ x y) := by
    simp [view,Shape.reflect,Shape.turn,rootZ,Nat.add_comm y x]
  constructor
  · intro e
    exact ⟨by rw [ey]; exact e.Y,by rw [ex]; exact e.X,by rw [ez]; exact e.Z⟩
  · intro e
    exact ⟨by rw [← ex]; exact e.Y,by rw [← ey]; exact e.X,by rw [← ez]; exact e.Z⟩

structure Move (r : Rule) (i q : Bool) (x y z m h : Nat) : Prop where
  fy : r.heldY = if i then 1 else 2
  fz : r.heldZ = if q then 0 else if i then 2 else 1
  hm : 1 ≤ m
  mul : m*h = x+y+z+2

theorem replay_cons (j : Job) (A : PackedHistory.Active (Fin s) j.batch)
    (tail : Rank j.batch → Policy (Fin s) (l.map Job.batch))
    (fit : ∀ i ∈ A.roots, F i = parentAt j)
    (next : ∀ h b, Replay G l (advance j F A.roots (A.exchange h)) (tail h) b) :
    ∀ b, Replay G (j::l) F (branch A tail) b := by
  rintro ⟨h,b⟩
  have ht := next h b
  rw [← RunClock.follow A tail h] at ht
  exact ⟨fit,ht⟩

namespace Move
variable (v : Move r i q x y z m h)

include v in
theorem count : m-1+1 = m := Nat.sub_add_cancel v.hm

def left (c : Counts) : Job :=
  ⟨r.Y c,xor i q,m-1,z,x+1,y+1,h,by rw [v.count,v.mul]; omega⟩

def right (c : Counts) : Job :=
  ⟨r.Z c,!(xor i q),m-1,y,x+1,z+1,h,by rw [v.count,v.mul]; omega⟩

theorem tags (c : Counts) : [v.left c,v.right c].map cert = [(r.Y c,m),(r.Z c,m)] := by
  simp [cert,left,right,v.count]

theorem left_shapes (c : Counts) :
    parentAt (v.left c) = view i q (rootY (x+h) z) ∧
    childAt (v.left c) 0 = view i q (rootY x z) ∧
    childAt (v.left c) 3 = view i q (rootX y z) := by
  have eq (a : Shape) : face (r.Y c) (xor i q) a = view i q a.turn := by
    have fy := v.fy
    rcases a with ⟨_,_,_,l⟩
    cases i <;> cases q <;> cases l <;> simp [face,Rule.Y,fy,view,Shape.turn,Shape.reflect]
  simp [parentAt,childAt,left,eq,Interpolate.sourceLength,Interpolate.targetLength,
    rootX,rootY,Shape.turn,Nat.add_assoc,Nat.add_left_comm,Nat.add_comm]

theorem right_shapes (c : Counts) :
    parentAt (v.right c) = view i q (rootZ (x+h) y) ∧
    childAt (v.right c) 0 = view i q (rootZ x y) ∧
    childAt (v.right c) 3 = view i q (rootX y z) := by
  have eq (a : Shape) : face (r.Z c) (!(xor i q)) a = view i q a.reflect.turn.turn := by
    have fz := v.fz
    rcases a with ⟨_,_,_,l⟩
    cases i <;> cases q <;> cases l <;> simp [face,Rule.Z,fz,view,Shape.turn,Shape.reflect]
  simp [parentAt,childAt,right,eq,Interpolate.sourceLength,Interpolate.targetLength,
    rootX,rootZ,Shape.turn,Shape.reflect,Nat.add_assoc,Nat.add_left_comm,Nat.add_comm]

def mid (F : Shapes s) (w : State s c) (u : Rank (r.Y c)) :=
  advance (v.left c) F w.y ((w.left r).exchange u)

def after (F : Shapes s) (w : State s c) (u : Rank (r.Y c)) (t : Rank (r.Z c)) :=
  advance (v.right c) (v.mid F w u) w.z ((w.right r).exchange t)

theorem result (a : At F w (x+h) y z (view i q)) (u : Rank (r.Y c)) (t : Rank (r.Z c)) :
    At (v.after F w u t) (w.move r u t) x y z (view i q) := by
  obtain ⟨_,y₀,y₁⟩ := v.left_shapes c
  obtain ⟨_,z₀,z₁⟩ := v.right_shapes c
  have dis := w.disjoint.2.2.2
  constructor
  · intro b hb
    rw [State.new_output] at hb
    unfold after mid advance
    rcases hb with hx|hy|hz
    · rw [ite_eq_right ((dis b).2.1 hx).2,ite_eq_right ((dis b).2.1 hx).1,a.X _ hx]
    · have e : b ∈ w.y := ((w.left r).legal u).1.subset hy
      rw [ite_eq_right ((dis b).2.2 e),ite_eq_left e,ite_eq_left hy,y₁]
    · have e : b ∈ w.z := ((w.right r).legal t).1.subset hz
      rw [ite_eq_left e,ite_eq_left hz,z₁]
  · intro b hb
    obtain ⟨hy,no⟩ := List.mem_filter.mp (show b ∈ stay (w.left r) u from hb)
    have e : b ∉ (w.left r).exchange u := by simpa using no
    unfold after mid advance
    rw [ite_eq_right ((dis b).2.2 hy),ite_eq_left (show b ∈ w.y from hy),ite_eq_right e,y₀]
  · intro b hb
    obtain ⟨hz,no⟩ := List.mem_filter.mp (show b ∈ stay (w.right r) t from hb)
    have e : b ∉ (w.right r).exchange t := by simpa using no
    unfold after advance
    rw [ite_eq_left (show b ∈ w.z from hz),ite_eq_right e,z₀]

theorem replay (a : At F w (x+h) y z (view i q))
    (tail : State s (r.step c) → Policy (Fin s) (l.map Job.batch))
    (ok : ∀ u t, ∀ b, Replay G l (v.after F w u t) (tail (w.move r u t)) b) :
    ∀ b, Replay G (v.left c :: v.right c :: l) F
      (branch (w.left r) (fun u => branch (w.right r) (fun t => tail (w.move r u t)))) b := by
  refine replay_cons (l:=v.right c :: l) (v.left c) (w.left r)
    (fun u => branch (w.right r) (fun t => tail (w.move r u t)))
    (fun z hz => (a.Y z hz).trans (v.left_shapes c).1.symm) (fun u => ?_)
  refine replay_cons (l:=l) (v.right c) (w.right r) (fun t => tail (w.move r u t)) ?_ (ok u)
  intro z hz
  have ne : z ∉ w.y := fun e => (w.disjoint.2.2.2 z).2.2 e hz
  change v.mid F w u z = _
  unfold mid advance
  rw [ite_eq_right ne]
  exact (a.Z _ hz).trans (v.right_shapes c).1.symm

end Move
end ThinMatmul.ClockPlan
