import ThinMatmul.RunClockVisit

/-!
# The adaptive policy for an entire list of dyadic pairs

Ranks may be chosen independently. Each continuation uses the
actual numbered roots returned by the preceding two moves.
-/
namespace ThinMatmul.RunClock.Config
open PackedHistory ReaderPolicy
open ThinMatmul.Dyadic (Pair)
variable {s : Nat} {c : Counts} (a : Config)

def advance (p : Pair) (c : Counts) :=
  (a.next p (c.side (a.chooseZ p))).side (a.chooseZ p)

def batches : List Pair → Counts → List Batch
  | [],_ => []
  | p::ps,c =>
      a.visit p (c.side (a.chooseZ p)) (batches ps (a.advance p c))

theorem length (ps : List Pair) (c : Counts) : (a.batches ps c).length = 4*ps.length := by
  induction ps generalizing c with
  | nil => rfl
  | cons p ps ih =>
    rw [batches,visit]
    simp only [List.length_cons,ih,Nat.mul_succ]

noncomputable def policy : (ps : List Pair) → {c : Counts} →
    State s c → Policy (Fin s) (a.batches ps c)
  | [],_,_ => ()
  | p::ps,_,w =>
      a.play p (w.side (a.chooseZ p)) fun u => policy ps (u.side (a.chooseZ p))

theorem moves (ps : List Pair) (w : State s c) (v : History (a.batches ps c)) (i : Fin s)
    (j : Nat) (hj : j < ps.length) :
    TwoMoves (choice 0 (PackedLink.natural (a.policy ps w)) v i.val) (4*j) := by
  induction ps generalizing c j with
  | nil => contradiction
  | cons p ps ih =>
    let tail := fun u : State s (a.next p (c.side (a.chooseZ p))) =>
      a.policy ps (u.side (a.chooseZ p))
    cases j with
    | zero => exact a.two p (w.side (a.chooseZ p)) tail v i
    | succ j =>
      obtain ⟨u,v',same⟩ := a.after p (w.side (a.chooseZ p)) tail v i
      have eq (k : Nat) :
          choice 0 (PackedLink.natural (a.policy (p::ps) w)) v i.val (k+4) =
          choice 0 (PackedLink.natural (tail u)) v' i.val k := same _
      rw [Nat.mul_succ,TwoMoves]
      simp only [show 4*j+4+1 = 4*j+1+4 by omega,
        show 4*j+4+2 = 4*j+2+4 by omega,show 4*j+4+3 = 4*j+3+4 by omega,eq]
      exact ih (u.side (a.chooseZ p)) v' j (Nat.lt_of_succ_lt_succ hj)

theorem timetable (ps : List Pair) (w : State s c) (v : History (a.batches ps c)) (i : Fin s) :
    Timetable 0 (PackedLink.natural (a.policy ps w)) v i.val (shift ps) ps := by
  intro u p t split
  refine ⟨a.moves ps w v i _ (by rw [split,List.length_append,List.length_cons]; omega),?_⟩
  intro j lo hi f hit _
  subst ps
  exact right_shift _ _ _ _ _ j lo hi f hit _

end ThinMatmul.RunClock.Config
