import SeedRibbon

/-! Relate an executable rational list to the real graded program.
The relation is preserved by copying, wiring and placing a program
inside a larger buffer. -/
set_option autoImplicit false
set_option maxHeartbeats 800000
set_option maxRecDepth 6200
set_option cleanup.letToHave false
namespace ThinMatmul.IntegralAlgebra.Initial.Replay
open Population (ell)
open SmoothOrders (needed lengthAt Reserved reservation)
open SingleRun.Spare (reserved)
open SpareCopies Layer IntegralLayers WindowPower GradedMoments
attribute [local instance] Lean.Grind.Semiring.natCast
variable {m n d t p H P : ℕ} {gs : SingleRun.Lists} {W : needed n gs → ℕ}
  (R : Reserved n H (lengthAt n gs) p m W)

open RationalStop (real)
open ChainRows (Ribbon)
variable {S T : Type} {C : ℕ} {hm : 0 < m} {s : Schedule S} {v : Schedule T}

structure Replays (a : Ribbon hm S P) (g : Graded hm n d C P s) : Prop where
  fs : a.fs = g.fs
  bs : g.bs = a.bs.map real

variable {a b : Ribbon hm S P} {f g : Graded hm n d C P s}

theorem Replays.seq (u : Replays a f) (w : Replays b g) :
    Replays (b.seq a) (f.append g) := by
  constructor
  · simp only [Graded.append,ChainRows.Ribbon.seq,u.fs,w.fs]
  · simp only [Graded.append,Tape.join,Graded.tape,raw,ChainRows.Ribbon.seq,u.bs,w.bs,
      List.map_append,List.map_map,List.length_map,u.fs]
    rfl

def duplicate (H : ℕ) (a : Ribbon hm S P) : Ribbon hm (Fin H × S) P :=
  ⟨Parallel.repeatSteps H a.fs,a.bs.map (fun b =>
    ⟨b.lo,b.hi,b.τ,b.positive,fun i => b.grade i.2,b.charge⟩)⟩

theorem Replays.dup (u : Replays a f) (H : ℕ) :
    Replays (duplicate H a) (f.copies H) := by
  constructor
  · simp only [duplicate,Graded.copies,u.fs]
  · simp only [duplicate,Graded.copies,u.bs,List.map_map]
    rfl

def place (p : Layout S T) (a : Ribbon hm S P) : Ribbon hm T P :=
  ⟨a.fs.map (Graded.embedStep p),a.bs.map (fun b =>
    ⟨b.lo,b.hi,b.τ,b.positive,fun i => ((p.get i).map b.grade).getD 0,b.charge⟩)⟩

theorem Replays.place (u : Replays a f) (p : Layout S T) (h : s.entries.Nodup) (e : v.entries.Nodup) :
    Replays (place p a) (f.embed p v h e) := by
  constructor
  · simp only [Replay.place,Graded.embed,u.fs]
  · simp only [Replay.place,Graded.embed,u.bs,List.map_map]
    apply List.map_congr_left
    intro b _
    simp only [Function.comp_def,Graded.embedBand,real]
    congr 1
    funext i
    cases p.get i <;> simp

theorem simple (x : S → Option S) : Replays (ChainRows.Ribbon.wire hm P x)
    (Graded.wire hm n d C P s x) :=
  ⟨rfl,by simp [ChainRows.Ribbon.wire,Graded.wire,real]⟩

def enclose (p : Layout S T) (src : S → Option T) (dst : T → Option S) (a : Ribbon hm S P) :=
  let pre := ChainRows.Ribbon.wire hm P (fun i => (p.get i).bind src)
  let post := ChainRows.Ribbon.wire hm P (fun j => (dst j).map p.put)
  (post.seq (place p a)).seq pre

theorem Replays.enclose (u : Replays a f) (p : Layout S T) (h : s.entries.Nodup) (e : v.entries.Nodup)
    (src : S → Option T) (dst : T → Option S) :
    Replays (enclose p src dst a) (f.stage p h e src dst) :=
  (simple _).seq ((u.place p h e).seq (simple _))

end ThinMatmul.IntegralAlgebra.Initial.Replay
