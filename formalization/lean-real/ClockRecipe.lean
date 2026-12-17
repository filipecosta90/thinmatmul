import ClockRoute

/-! Generate the four jobs for each dyadic pair from the inner endpoint
outwards. No search for an equivalent routing is needed. -/
set_option maxHeartbeats 600000
set_option maxRecDepth 4200
namespace ThinMatmul.LiveCap.Computed
open MultiState PackedBranch PackedHistory ClockPlan
open RunClock (State Counts)
open ThinMatmul.Dyadic (Pair)
variable {I J : Type} {s n : ℕ} {F G : Shapes s} {j : Job} {jobs : List Job}

open ThinMatmul.Dyadic (Path)
variable {a : RunClock.Config} {p : Pair} {ps : List Pair}
    {c : Counts} {X Y Z x y z lo hi : ℕ}

def Series (a : RunClock.Config) (ps : List Pair) (c : Counts) (X Y Z x y z : ℕ) :=
  {v : Route a ps c X Y Z x y z // Exact a ps v.jobs}

def prepend (a : RunClock.Config) (c : Counts) (hp : p.Valid)
    (hx : X+1 = p.after) (hy : Y+Z+1 = p.after)
    (tail : Series a ps (a.advance p c) X Y Z x y z) :
    Series a (p::ps) c (X+p.h)
      (if a.chooseZ p then Y else Y+p.h) (if a.chooseZ p then Z+p.h else Z) x y z := by
  obtain ⟨e,f,g,h,k⟩ := ThinMatmul.Dyadic.Pair.moves hp
  rw [Nat.add_mul,Nat.one_mul] at f g
  let B := if a.chooseZ p then Z else Y
  let C := if a.chooseZ p then Y else Z
  have sum : B+C=Y+Z := by unfold B C; split <;> omega
  have one : Move (a.rule p false) (a.chooseZ p) false X (B+p.h) C (2*p.u-1) p.h :=
    ⟨rfl,rfl,by omega,by omega⟩
  have two : Move (a.rule p true) (a.chooseZ p) true B X C (2*p.u-2) p.h :=
    ⟨rfl,rfl,by omega,by omega⟩
  let t : Series a ps (a.advance p c) X (if a.chooseZ p then C else B)
      (if a.chooseZ p then B else C) x y z := by
    unfold B C
    cases a.chooseZ p <;> simp only [Bool.false_eq_true,ite_false,ite_true] <;> exact tail
  let r : Series a (p::ps) c (X+p.h) (if a.chooseZ p then C else B+p.h)
      (if a.chooseZ p then B+p.h else C) x y z :=
    ⟨_,LiveCap.pair one two t.val hp hx t.property⟩
  have u : (if a.chooseZ p then C else B+p.h) = (if a.chooseZ p then Y else Y+p.h) := by
    unfold B C;cases a.chooseZ p <;> rfl
  have v : (if a.chooseZ p then B+p.h else C) = (if a.chooseZ p then Z+p.h else Z) := by
    unfold B C;cases a.chooseZ p <;> rfl
  rw [← u,← v]
  exact r

private theorem split_path {qs : List Pair} (h : Path (qs++[p]) lo hi) :
    Path qs lo p.after ∧ p.Valid ∧ p.before = hi := by
  induction qs generalizing lo with
  | nil =>
    cases h with
    | cons valid tail =>
      cases tail
      exact ⟨.nil _,valid,rfl⟩
  | cons q qs ih =>
    cases h with
    | cons valid tail =>
      obtain ⟨f,g,t⟩ := ih tail
      exact ⟨.cons valid f,g,t⟩

structure Recipe (a : RunClock.Config) (ps : List Pair) (x y z hi : ℕ) where
  X : ℕ
  Y : ℕ
  Z : ℕ
  left : X+1 = hi
  right : Y+Z+1 = hi
  run : ∀ c, Series a ps c X Y Z x y z

def recipe (a : RunClock.Config) (ps : List Pair) {hi : ℕ} (h : Path ps.reverse lo hi)
    (x y z : ℕ) (hx : x+1 = lo) (hy : y+z+1 = lo) :
    Recipe a ps x y z hi := by
  match ps with
  | [] =>
    have e : lo = hi := by cases h;rfl
    exact ⟨x,y,z,hx.trans e,hy.trans e,fun c => ⟨Route.empty a c x y z,.nil⟩⟩
  | p::ps =>
    rw [List.reverse_cons] at h
    have e := split_path h
    let v := recipe a ps e.1 x y z hx hy
    have b := (ThinMatmul.Dyadic.Pair.moves e.2.1).1
    have := v.left
    have := v.right
    have := e.2.2
    refine ⟨v.X+p.h,if a.chooseZ p then v.Y else v.Y+p.h,if a.chooseZ p then v.Z+p.h else v.Z,
      by omega,by split <;> omega,fun c => ?_⟩
    exact prepend a c e.2.1 v.left v.right (v.run (a.advance p c))

end ThinMatmul.LiveCap.Computed
