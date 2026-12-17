import LiveWindows

/-! Ordered split data for the four jobs of each pair. The first
move uses b on both batches. The second uses c for the reader and
a+1 for the batch whose held leg is X. -/
namespace ThinMatmul.LiveCap
open ThinMatmul.Dyadic (Pair Path)
open PackedBranch (Job)
open RunClock (Counts)
open ClockPlan (Route Move)
open Population (r)
variable {a : RunClock.Config} {p : Pair} {ps : List Pair}
    {c : Counts} {j : Job} {X Y Z x y z lo hi : ℕ}

abbrev Stamp := Pair × Bool × Bool

def steps (p : Pair) : List Stamp :=
  [(p,false,false),(p,false,true),(p,true,false),(p,true,true)]

structure Fits (a : RunClock.Config) (e : Stamp) (j : Job) : Prop where
  valid : e.1.Valid
  stride : j.r = e.1.h
  count : ReaderSwap.p e.2.1 (e.1.u-1) = j.p+1
  width : (if e.2.1 then (if e.2.2 then j.a+1 else j.c) else j.b) = (e.1.u-1)*j.r
  held : j.batch.held = if e.2.2 then
    (if e.2.1 then 0 else if a.chooseZ e.1 then 2 else 1)
    else (if a.chooseZ e.1 then 1 else 2)
  turn : j.sw = xor (xor (a.chooseZ e.1) e.2.1) e.2.2

def Exact (a : RunClock.Config) (ps : List Pair) (jobs : List Job) :=
  List.Forall₂ (Fits a) (ps.flatMap steps) jobs

theorem pair (one : Move (a.rule p false) (a.chooseZ p) false X (Y+p.h) Z (2*p.u-1) p.h)
    (two : Move (a.rule p true) (a.chooseZ p) true Y X Z (2*p.u-2) p.h)
    (tail : Route a ps (a.advance p c) X (if a.chooseZ p then Z else Y)
      (if a.chooseZ p then Y else Z) x y z)
    (valid : p.Valid) (hx : X+1 = p.after) (good : Exact a ps tail.jobs) :
    Exact a (p::ps) (Route.pair a p c one two tail).jobs := by
  let d := c.side (a.chooseZ p)
  let e := ((a.rule p false).step d).turn
  have pos := valid.1
  have mh : X+1 = (p.u-1)*p.h := hx
  have u : ReaderSwap.p false (p.u-1) = (2*p.u-1-1)+1 := by
    simp [ReaderSwap.p,ReaderSwap.a1]; omega
  have v : ReaderSwap.p true (p.u-1) = (2*p.u-2-1)+1 := by
    simp [ReaderSwap.p,ReaderSwap.a1]; omega
  change List.Forall₂ _ ((p,false,false)::(p,false,true)::(p,true,false)::(p,true,true)::ps.flatMap steps)
    (one.left d :: one.right d :: two.left e :: two.right e :: tail.jobs)
  exact .cons ⟨valid,rfl,u,mh,rfl,by simp [Move.left]⟩
    (.cons ⟨valid,rfl,u,mh,rfl,by simp [Move.right]⟩
    (.cons ⟨valid,rfl,v,mh,rfl,by simp [Move.left]⟩
    (.cons ⟨valid,rfl,v,mh,rfl,by simp [Move.right]⟩ good)))

theorem prepend (a : RunClock.Config) (c : Counts) (hp : p.Valid)
    (hx : X+1 = p.after) (hy : Y+Z+1 = p.after)
    (tail : Route a ps (a.advance p c) X Y Z x y z) (good : Exact a ps tail.jobs) :
    ∃ u : Route a (p::ps) c (X+p.h)
      (if a.chooseZ p then Y else Y+p.h) (if a.chooseZ p then Z+p.h else Z) x y z,
        Exact a (p::ps) u.jobs := by
  obtain ⟨e,f,g,h,k⟩ := Dyadic.Pair.moves hp
  rw [Nat.add_mul,Nat.one_mul] at f g
  let B := if a.chooseZ p then Z else Y
  let C := if a.chooseZ p then Y else Z
  have sum : B+C=Y+Z := by unfold B C; split <;> omega
  have one : Move (a.rule p false) (a.chooseZ p) false X (B+p.h) C (2*p.u-1) p.h :=
    ⟨rfl,rfl,by omega,by omega⟩
  have two : Move (a.rule p true) (a.chooseZ p) true B X C (2*p.u-2) p.h :=
    ⟨rfl,rfl,by omega,by omega⟩
  have t : ∃ v : Route a ps (a.advance p c) X (if a.chooseZ p then C else B)
      (if a.chooseZ p then B else C) x y z, Exact a ps v.jobs := by
    unfold B C
    cases a.chooseZ p <;> simp <;> exact ⟨tail,good⟩
  obtain ⟨v,fit⟩ := t
  have r : ∃ u : Route a (p::ps) c (X+p.h) (if a.chooseZ p then C else B+p.h)
      (if a.chooseZ p then B+p.h else C) x y z, Exact a (p::ps) u.jobs :=
    ⟨_,pair one two v hp hx fit⟩
  unfold B C at r
  revert r
  cases a.chooseZ p <;> simp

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

theorem recipe (a : RunClock.Config) (h : Path ps.reverse lo hi)
    (x y z : ℕ) (hx : x+1 = lo) (hy : y+z+1 = lo) :
    ∃ X Y Z, X+1 = hi ∧ Y+Z+1 = hi ∧
    ∀ c, ∃ R : Route a ps c X Y Z x y z, Exact a ps R.jobs := by
  induction ps generalizing hi with
  | nil =>
    cases h
    exact ⟨x,y,z,hx,hy,fun c => ⟨Route.empty a c x y z,.nil⟩⟩
  | cons p ps ih =>
    rw [List.reverse_cons] at h
    obtain ⟨t,hp,rfl⟩ := split_path h
    obtain ⟨X,Y,Z,g,f,tail⟩ := ih t
    have e := (Dyadic.Pair.moves hp).1
    refine ⟨X+p.h,if a.chooseZ p then Y else Y+p.h,if a.chooseZ p then Z+p.h else Z,
      by omega,by split <;> omega,?_⟩
    intro c
    obtain ⟨b,fit⟩ := tail (a.advance p c)
    exact prepend a c hp g f b fit

end ThinMatmul.LiveCap
