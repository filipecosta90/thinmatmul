import WindowState
import SeedOrder
/-! Reconstruct the state of the actual group from its first two layouts.
The implementation never enumerates the possible histories. -/
set_option autoImplicit false
set_option maxRecDepth 6000
set_option maxHeartbeats 1800000
namespace ThinMatmul.LiveChart.Clock
open PackedBranch PackedHistory RunClock
open ThinMatmul.Dyadic (Pair)
variable {s : ℕ} {jobs : List Job} {F G : Shapes s} {c : Counts}

theorem transport {l ls : List Batch} (e : l = ls) (p : Policy (Fin s) l) :
    first (l:=ls) (e ▸ p) = first p ∧ second (l:=ls) (e ▸ p) = second p := by
  subst ls; exact ⟨rfl,rfl⟩

def names (a : Config) (p : Pair) (q : Plan s jobs F G) :=
  if a.chooseZ p then (two q,one q) else (one q,two q)

theorem names_ok (a : Config) (p : Pair) (ps : List Pair) (q : Plan s jobs F G)
    (stable : ClockPlan.Stable q) (w : State s c)
    (e : a.batches (p::ps) c = jobs.map Job.batch)
    (ok : q.policy = (e ▸ a.policy (p::ps) w)) : names a p q = (w.y,w.z) := by
  have h := identify a p ps w
  obtain ⟨f,g⟩ := transport e (a.policy (p::ps) w)
  unfold names
  rw [one_eq,two_eq q stable,ok,f,g,h.1,h.2]
  cases a.chooseZ p <;> rfl

def restore (a : Config) (ps : List Pair) (q : Plan s jobs F G) (stable : ClockPlan.Stable q)
    (ok : ∃ (c : Counts) (w : State s c) (e : a.batches ps c = jobs.map Job.batch),
      q.policy = (e ▸ a.policy ps w)) :
    Σ c : Counts, {w : State s c // ∃ e : a.batches ps c = jobs.map Job.batch,
      q.policy = (e ▸ a.policy ps w)} := by
  cases ps with
  | nil =>
    refine ⟨_,start s,?_⟩
    obtain ⟨c,w,e,h⟩ := ok
    exact ⟨e,h⟩
  | cons p ps =>
    let y := (names a p q).1
    let z := (names a p q).2
    let x := complement y z
    let d : Counts := ⟨x.length,y.length,z.length⟩
    have fits : (x ++ (y ++ z)).Perm (List.finRange s) := by
      obtain ⟨c,w,e,h⟩ := ok
      dsimp only [x,y,z]
      rw [names_ok a p ps q stable w e h]
      exact ((free w).append_right _).trans w.perm
    let v : State s d := ⟨x,y,z,rfl,rfl,rfl,fits⟩
    refine ⟨d,v,?_⟩
    obtain ⟨c,w,e,h⟩ := ok
    have f := names_ok a p ps q stable w e h
    have hd : d = c := by
      have a₁ : x.length = c.x := by
        dsimp only [x,y,z]
        rw [f]
        exact (free w).length_eq.trans w.lx
      have a₂ : y.length = c.y := by unfold y; rw [f]; exact w.ly
      have a₃ : z.length = c.z := by unfold z; rw [f]; exact w.lz
      unfold d
      rw [a₁,a₂,a₃]
    subst c
    refine ⟨e,?_⟩
    rw [same a p ps w v (congrArg Prod.fst f) (congrArg Prod.snd f)]
    exact h
end ThinMatmul.LiveChart.Clock

namespace ThinMatmul.LiveChart
open PackedBranch PackedHistory
open RunClock (Counts State)
open Adaptive (cfg)
open LiveCap (Site)
open PackedLink (natural)
variable {n d s : ℕ} {V : Dots} {jobs : List Job} {F G : Shapes s}
    {q : Plan s jobs F G} {u : Site n d s jobs V} {z : Adaptive}

attribute [local csimp] chunk_eq
def canonicalBook (mark : LiveCap.Marked (cfg n z) u.chunk q)
    (o : Cut.Order u F) (ord : o.seq.reverse.Pairwise Before) :
    {B : Book z o // Auth z o B q} := by
  let a := cfg n z
  let ps := ZeroTilt.pairs n u.chunk
  have initial : ∃ (c : Counts) (w : State s c) (e : a.batches ps c = jobs.map Job.batch),
      q.policy = (e ▸ a.policy ps w) := by
    obtain ⟨_,_,_,_,_,p⟩ := mark.policy
    exact p
  let x := Clock.restore a ps q mark.stable initial
  refine ⟨⟨ord,x.1,x.2.val,by rw [batches_eq,total]; exact x.2.property.choose⟩,?_⟩
  have transport {l r : List Batch} (e : l = r) (P : Policy (Fin s) l) :
      (⟨r,natural (bs:=r) (e ▸ P)⟩ : Policies) = ⟨l,natural P⟩ := by
    subst r; rfl
  change (⟨_,natural q.policy⟩ : Policies) =
    ⟨_,natural ((cfg n z).policy (o.seq.reverse.flatMap ticks) x.2.val)⟩
  rw [total]
  refine (congrArg (fun P => (⟨jobs.map Job.batch,natural P⟩ : Policies)) x.2.property.choose_spec).trans ?_
  exact transport _ _

end ThinMatmul.LiveChart
