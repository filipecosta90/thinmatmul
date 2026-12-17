import ThinMatmul.RunClockPolicy

/-!
# The two moves of a visit

The first move decreases X. For the second one we call the chosen
leg Y and the remaining leg Z, temporarily swapping their names when
needed. The X-reader then sees just the former X outputs, including
the outputs that moved to X by exchange on the first move.
-/
namespace ThinMatmul.RunClock
open PackedHistory ReaderPolicy
open ThinMatmul.Dyadic (Pair)
variable {s : Nat} {c : Counts} {l : List Batch}

structure Config where
  n : Nat
  M : Nat
  chooseZ : Pair → Bool

namespace Config
variable (a : Config) (p : Pair)

/-- The two rounded rates with f = (n+2M)/(2n). -/
def raw (second : Bool) (size : Nat) :=
  if second then size*(a.n+2*a.M)/(2*a.n*p.u)
  else size*(2*a.n-(a.n+2*a.M))/(2*a.n*p.u-(a.n+2*a.M))

def rule (second : Bool) : Rule where
  number m := min (a.raw p second m) m
  fit _ := Nat.min_le_right _ _
  heldY := if a.chooseZ p then 1 else 2
  heldZ := if second then 0 else if a.chooseZ p then 2 else 1

theorem rounded (hn : 4 ≤ a.n) (hm : a.M^2 ≤ a.n) (hp : p.Valid) (j : Bool) (m : Nat) :
    (a.rule p j).number m = a.raw p j m := by
  obtain ⟨u,v⟩ := PackedPool.rounded_rate hp.1 (PackedPool.freq_bound hn hm) (by omega) m
  apply Nat.min_eq_left
  have pos : 0 < p.u := by have := hp.1; omega
  apply Nat.le_trans (Nat.le_mul_of_pos_left _ pos)
  cases j
  · exact u
  · exact v

def next (c : Counts) : Counts :=
  ((a.rule p true).step ((a.rule p false).step c).turn).turn

def visit (c : Counts) (l : List Batch) :=
  let f := a.rule p false
  let g := a.rule p true
  let d := (f.step c).turn
  f.Y c :: f.Z c :: g.Y d :: g.Z d :: l

noncomputable section

def play (w : State s c) (tail : State s (a.next p c) → Policy (Fin s) l) :
    Policy (Fin s) (a.visit p c l) :=
  let f := a.rule p false
  let g := a.rule p true
  branch (w.left f) fun i =>
  branch (w.right f) fun j =>
  let u := (w.move f i j).turn
  branch (u.left g) fun r =>
  branch (u.right g) fun t =>
  tail (u.move g r t).turn

theorem two (w : State s c) (tail : State s (a.next p c) → Policy (Fin s) l)
    (v : History (a.visit p c l)) (i : Fin s) :
    TwoMoves (choice 0 (PackedLink.natural (a.play p w tail)) v i.val) 0 := by
  obtain ⟨r,q,j,t,v⟩ := v
  let f := a.rule p false
  let g := a.rule p true
  have hy : 0 ≠ (f.Y c).held := by simp [f,Rule.Y,rule]; split <;> decide
  have hz : 0 ≠ (f.Z c).held := by simp [f,Rule.Z,rule]; split <;> decide
  have hx : 0 ≠ (g.Y (f.step c).turn).held := by simp [f,g,Rule.Y,rule]; split <;> decide
  have hh : 0 = (g.Z (f.step c).turn).held := rfl
  unfold TwoMoves
  simp only [visit,play]
  rw [RunClock.first,later,later,later,later,later,later,RunClock.first,RunClock.first,RunClock.first]
  have law := w.disjoint.2.2.2 i
  have ly : i ∈ (w.left f).exchange r → i ∈ w.y := fun h => ((w.left f).legal r).1.subset h
  have lz : i ∈ (w.right f).exchange q → i ∈ w.z := fun h => ((w.right f).legal q).1.subset h
  have eq := w.new_output f r q i
  simp only [bit]
  grind [State.turn,State.left,State.right]

theorem after (w : State s c) (tail : State s (a.next p c) → Policy (Fin s) l)
    (v : History (a.visit p c l)) (i : Fin s) :
    ∃ w' : State s (a.next p c), ∃ v' : History l,
      ∀ j, choice 0 (PackedLink.natural (a.play p w tail)) v i.val (j+4) =
        choice 0 (PackedLink.natural (tail w')) v' i.val j := by
  obtain ⟨r,q,j,t,v⟩ := v
  exact ⟨(((w.move (a.rule p false) r q).turn).move (a.rule p true) j t).turn,v,
    fun k => by simp only [visit,play]; rw [later,later,later,later]⟩

end
end Config
end ThinMatmul.RunClock
