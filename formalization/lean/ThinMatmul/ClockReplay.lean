import ThinMatmul.ClockReplayMove

/-!
# Realizing all four jobs of every pair on the clock's actual roots

The route depends on the initial population and the lengths, but
neither on the ranking choices nor on the numbering of the roots.
The plan realizes the entire policy without sorting until the end.
-/
namespace ThinMatmul.ClockPlan
open PackedBranch MultiState RunClock
open ThinMatmul.Dyadic (Pair Path)
open PackedHistory (Policy Batch)
variable {s x y z X Y Z u v t lo hi : Nat} {c : Counts} {w : State s c} {i : Bool}
    {F G : Shapes s} {a : RunClock.Config} {p : Pair} {ps : List Pair}

theorem at_restore (e : At F w x y z (view i true)) :
    At F (w.turn.side i) y (if i then z else x) (if i then x else z) := by
  have f : At F w.turn y x z (view i false) := (at_turn i).mpr e
  cases i
  · exact f
  · exact (at_side true (w:=w.turn.side true) (x:=y) (y:=x) (z:=z)).mpr f

/-- The binary input and output maps use at most the product of
these two dimensions as their local row width. -/
def Sized (M : Nat) (j : Job) := j.p+1 ≤ M ∧ j.b+j.r+j.a ≤ M

theorem Sized.mono {l r : Nat} {j : Job} (h : Sized l j) (le : l ≤ r) : Sized r j :=
  ⟨Nat.le_trans h.1 le,Nat.le_trans h.2 le⟩

private theorem fits {b : Bool} {r : Rule} {m h : Nat} (u : Move r i b x y z m h)
    (c : Counts) {M : Nat} (le : x+h+y+z+2 ≤ M) :
    Sized M (u.left c) ∧ Sized M (u.right c) := by
  have e := u.mul
  have pos : 0 < h := by
    by_cases p : h = 0
    · rw [p,Nat.mul_zero] at e
      omega
    · omega
  have := Nat.le_mul_of_pos_right m pos
  simp only [Sized,Move.left,Move.right,u.count]
  omega

structure Route (a : RunClock.Config) (ps : List Pair) (c : Counts)
    (X Y Z x y z : Nat) where
  jobs : List Job
  sizes : ∀ j ∈ jobs, Sized (X+Y+Z+2) j
  listed : jobs.map cert = script a ps c
  batches : a.batches ps c = jobs.map Job.batch
  replay : ∀ {s} (F G : Shapes s) (w : State s c), At F w X Y Z →
    (List.ofFn G).Perm (roots (finish a c ps) x y z) →
    ∀ h, Replay G jobs F (batches ▸ a.policy ps w) h

namespace Route

def empty (a : RunClock.Config) (c : Counts) (x y z : Nat) :
    Route a [] c x y z x y z where
  jobs := []
  sizes := by simp
  listed := rfl
  batches := rfl
  replay _ _ _ h g _ := h.permutation.trans g.symm

private theorem cast_play {l l' : List Batch} (eq : l = l') (a : RunClock.Config) (p : Pair)
    (w : State s c) (k : State s (a.next p c) → Policy (Fin s) l) :
    (congrArg (a.visit p c) eq ▸ a.play p w k : Policy (Fin s) (a.visit p c l')) =
      a.play p w (fun u => eq ▸ k u) := by
  subst l'
  rfl

/-- The local Y coordinate is the long side selected for the second
move. Its global name can change between successive pairs. -/
def pair (a : RunClock.Config) (p : Pair) (c : Counts)
    (one : Move (a.rule p false) (a.chooseZ p) false X (Y+p.h) Z (2*p.u-1) p.h)
    (two : Move (a.rule p true) (a.chooseZ p) true Y X Z (2*p.u-2) p.h)
    (tail : Route a ps (a.advance p c) X (if a.chooseZ p then Z else Y)
      (if a.chooseZ p then Y else Z) x y z) :
    Route a (p::ps) c (X+p.h) (if a.chooseZ p then Z else Y+p.h)
      (if a.chooseZ p then Y+p.h else Z) x y z := by
  let i := a.chooseZ p
  let d := c.side i
  let e := ((a.rule p false).step d).turn
  refine ⟨one.left d :: one.right d :: two.left e :: two.right e :: tail.jobs,
    ?_,?_,congrArg (a.visit p d) tail.batches,?_⟩
  · have l := fits one d (M:=X+p.h+Y+p.h+Z+2) (by omega)
    have r := fits two e (M:=X+p.h+Y+p.h+Z+2) (by omega)
    intro j hj
    have q : Sized (X+p.h+Y+p.h+Z+2) j := by
      simp only [List.mem_cons] at hj
      rcases hj with rfl|rfl|rfl|rfl|t
      · exact l.1
      · exact l.2
      · exact r.1
      · exact r.2
      · exact (tail.sizes _ t).mono (by split <;> omega)
    exact q.mono (by split <;> omega)
  · simp only [List.map_cons,cert,Move.left,Move.right,one.count,two.count,tail.listed]
    rfl
  intro s F G w h g
  have first : At F (w.side i) (X+p.h) (Y+p.h) Z (view i false) := (at_side i).mp h
  let k := fun u : State s (a.next p d) => a.policy ps (u.side i)
  let k' : State s (a.next p d) → Policy (Fin s) (tail.jobs.map Job.batch) :=
    fun u => tail.batches ▸ k u
  have base : ∀ b, Replay G
      (one.left d :: one.right d :: two.left e :: two.right e :: tail.jobs) F
      (a.play p (w.side i) k') b := by
    refine one.replay (l:=two.left e :: two.right e :: tail.jobs) first
      (fun u => branch (u.turn.left (a.rule p true)) fun r =>
        branch (u.turn.right (a.rule p true)) fun t =>
          k' (u.turn.move (a.rule p true) r t).turn) ?_
    intro u v
    have second := (at_turn i).mp (one.result first u v)
    refine two.replay (l:=tail.jobs) second (fun b => k' b.turn) ?_
    intro r t
    exact tail.replay _ G _ (at_restore (two.result second r t)) g
  have cast := cast_play tail.batches a p (w.side i) k
  rw [← show _ = a.play p (w.side i) k' from cast] at base
  exact base

theorem prepend (a : RunClock.Config) (c : Counts) (hp : p.Valid)
    (hx : X+1 = p.after) (hy : Y+Z+1 = p.after)
    (tail : Route a ps (a.advance p c) X Y Z x y z) :
    Nonempty (Route a (p::ps) c (X+p.h)
      (if a.chooseZ p then Y else Y+p.h) (if a.chooseZ p then Z+p.h else Z) x y z) := by
  obtain ⟨e,f,g,h,k⟩ := Dyadic.Pair.moves hp
  rw [Nat.add_mul,Nat.one_mul] at f g
  let B := if a.chooseZ p then Z else Y
  let C := if a.chooseZ p then Y else Z
  have sum : B+C=Y+Z := by unfold B C; split <;> omega
  have one : Move (a.rule p false) (a.chooseZ p) false X (B+p.h) C (2*p.u-1) p.h :=
    ⟨rfl,rfl,by omega,by omega⟩
  have two : Move (a.rule p true) (a.chooseZ p) true B X C (2*p.u-2) p.h :=
    ⟨rfl,rfl,by omega,by omega⟩
  have g : Route a ps (a.advance p c) X (if a.chooseZ p then C else B)
      (if a.chooseZ p then B else C) x y z := by
    unfold B C
    split <;> exact tail
  have r := pair a p c one two g
  unfold B C at r
  split at r <;> rename_i e <;> simp [e] at r ⊢ <;> exact ⟨r⟩


private theorem unsnoc {qs : List Pair} (h : Path (qs++[p]) lo hi) :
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

theorem of_path (a : RunClock.Config) (h : Path ps.reverse lo hi)
    (x y z : Nat) (hx : x+1 = lo) (hy : y+z+1 = lo) :
    ∃ X Y Z, X+1 = hi ∧ Y+Z+1 = hi ∧ ∀ c, Nonempty (Route a ps c X Y Z x y z) := by
  induction ps generalizing hi with
  | nil =>
    cases h
    exact ⟨x,y,z,hx,hy,fun c => ⟨empty a c x y z⟩⟩
  | cons p ps ih =>
    rw [List.reverse_cons] at h
    obtain ⟨t,hp,rfl⟩ := unsnoc h
    obtain ⟨X,Y,Z,g,f,tail⟩ := ih t
    have e := (Dyadic.Pair.moves hp).1
    refine ⟨X+p.h,if a.chooseZ p then Y else Y+p.h,if a.chooseZ p then Z+p.h else Z,
      by omega,by split <;> omega,?_⟩
    intro c
    obtain ⟨b⟩ := tail (a.advance p c)
    exact prepend a c hp g f b

theorem plan (v : Route a ps c X Y Z x y z) (h : At F w X Y Z)
    (g : (List.ofFn G).Perm (roots (finish a c ps) x y z)) :
    ∃ P : Plan s v.jobs F G, Stable P ∧ P.policy = (v.batches ▸ a.policy ps w) :=
  of_clock a ps w v.batches (v.replay F G w h g)

private theorem axes (b : Job) (w : Layout s b) (V : MultiState.Block b.batch.s) :
    (List.ofFn (w.axes V)).Perm
      ((List.ofFn V.active).map (face b.batch b.sw) ++
       (List.ofFn w.rest).map (face b.batch b.sw)) := by
  rw [Layout.axes,orient_shape,← List.map_ofFn,← List.map_append]
  exact (perm_join ..).map _

theorem act {b : Job} (w : Layout s b) : Act b (List.ofFn w.start) (List.ofFn w.finish) :=
  Act.reorder (action b ((List.ofFn w.rest).map (face b.batch b.sw))) (axes ..) (axes ..)

theorem of_plan {l : List Job} (P : Plan s l F G) : Play l (List.ofFn F) (List.ofFn G) := by
  induction P with
  | done π perm eq =>
    apply Play.nil
    rw [eq,← list_of_range,← List.map_map,← list_of_range]
    exact perm.map _
  | sort b _ ih => exact .step (act b) ih
  | @fork j l G b _ ih =>
    let h : PackedHistory.Rank j.batch := ⟨0,PackedHistory.bin_pos j.batch.fit⟩
    exact .step (act b) ((ih h).reorder (perm_next b h).symm (List.Perm.refl _))

private def number (c : Counts) := c.x + c.y + c.z

private theorem step_size (r : Rule) (c : Counts) : number (r.step c) = number c := by
  have := r.fit c.y
  have := r.fit c.z
  simp only [number,Rule.step]
  omega

private theorem side_size (c : Counts) (i : Bool) : number (c.side i) = number c := by
  cases i <;> simp [number,Counts.side] <;> omega

private theorem turn_size (c : Counts) : number c.turn = number c := by
  simp only [number,Counts.turn]
  omega

theorem length (a : RunClock.Config) (ps : List Pair) (c : Counts) (x y z : Nat) :
    (roots (finish a c ps) x y z).length = c.x+c.y+c.z := by
  simp only [roots,copies,List.length_append,List.length_replicate]
  change number (finish a c ps) = number c
  induction ps generalizing c with
  | nil => rfl
  | cons p ps ih =>
    refine (ih (a.advance p c)).trans ?_
    rw [RunClock.Config.advance,side_size,RunClock.Config.next,turn_size,step_size,
      turn_size,step_size,side_size]

theorem realize (v : Route a ps c X Y Z x y z) (h : At F w X Y Z) :
    Play v.jobs (roots c X Y Z) (roots (finish a c ps) x y z) ∧
    ∃ G : Shapes s, (List.ofFn G).Perm (roots (finish a c ps) x y z) ∧
      ∃ P : Plan s v.jobs F G, Stable P ∧ P.policy = (v.batches ▸ a.policy ps w) := by
  let B := roots (finish a c ps) x y z
  have len : s = B.length := by
    have t := w.perm.length_eq
    rw [List.length_append,List.length_append,w.lx,w.ly,w.lz,List.length_finRange] at t
    rw [show B.length = _ from length a ps c x y z]
    omega
  let G : Shapes s := fun i => B.get (Fin.cast len i)
  have g : (List.ofFn G).Perm B := by rw [show List.ofFn G = B from list_of_get B len]
  obtain ⟨P,u,r⟩ := v.plan h g
  exact ⟨(of_plan P).reorder h.permutation.symm g.symm,G,g,P,u,r⟩

/-- The complete chronological schedule, with the same four
certificates per pair as ClockPlan.initial and the exact policy of
the one-family clock. Every root ends at a scalar factor. -/
theorem initial_policy (a : RunClock.Config) (path : Path ps 1 hi) :
    ∃ y z, y+z+1 = hi ∧ ∀ s, ∃ jobs B,
      Play jobs (List.replicate s (rootX y z)) B ∧
      (∀ b ∈ B, b.x = 1 ∧ b.y = 1 ∧ b.z = 1) ∧
      jobs.map cert = script a ps.reverse ⟨s,0,0⟩ ∧
      (∀ j ∈ jobs, Sized (2*hi) j) ∧
      ∃ e : a.batches ps.reverse ⟨s,0,0⟩ = jobs.map Job.batch,
      ∃ G : Shapes s, (List.ofFn G).Perm B ∧
      ∃ P : Plan s jobs (fun _ => rootX y z) G,
        Stable P ∧ P.policy = (e ▸ a.policy ps.reverse (start s)) := by
  obtain ⟨X,Y,Z,top,sum,run⟩ := of_path (ps:=ps.reverse) a
    (by rw [List.reverse_reverse]; exact path) 0 0 0 rfl rfl
  refine ⟨Y,Z,sum,?_⟩
  intro s
  obtain ⟨b⟩ := run ⟨s,0,0⟩
  have h : At (fun _ => rootX Y Z) (start s) X Y Z :=
    ⟨fun _ _ => rfl,fun _ h => (by cases h),fun _ h => (by cases h)⟩
  obtain ⟨play,G,g,P,u,r⟩ := b.realize h
  have begin_eq : roots ⟨s,0,0⟩ X Y Z = List.replicate s (rootX Y Z) := by
    simp [roots,copies]
  rw [begin_eq] at play
  refine ⟨b.jobs,_,play,?_,b.listed,fun j t => (b.sizes j t).mono (by omega),b.batches,G,g,P,u,r⟩
  intro t ht
  simp only [roots,copies,List.mem_append,List.mem_replicate,id_eq] at ht
  rcases ht with ((⟨_,rfl⟩|⟨_,rfl⟩)|⟨_,rfl⟩) <;> exact ⟨rfl,rfl,rfl⟩

theorem initial (a : RunClock.Config) {ps : List Pair} {hi : Nat} (path : Path ps 1 hi) :
    ∃ y z, y+z+1 = hi ∧ ∀ s, ∃ jobs B,
      Play jobs (List.replicate s (rootX y z)) B ∧
      (∀ b ∈ B, b.x = 1 ∧ b.y = 1 ∧ b.z = 1) ∧
      jobs.map cert = script a ps.reverse ⟨s,0,0⟩ := by
  obtain ⟨y,z,sz,run⟩ := initial_policy a path
  refine ⟨y,z,sz,?_⟩
  intro s
  obtain ⟨jobs,B,h,unit,e,_⟩ := run s
  exact ⟨jobs,B,h,unit,e⟩

end Route
end ThinMatmul.ClockPlan
