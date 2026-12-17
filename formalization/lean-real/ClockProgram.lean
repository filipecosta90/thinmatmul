import ClockGroup

/-! Consecutive computed groups for one of the three runs. -/
set_option maxHeartbeats 600000
set_option maxRecDepth 4200
namespace ThinMatmul.LiveCap.Computed
open MultiState PackedBranch PackedHistory ClockPlan
open RunClock (State Counts)
open ThinMatmul.Dyadic (Pair)
variable {I J : Type} {s n : ℕ} {F G : Shapes s} {j : Job} {jobs : List Job}

open ThinMatmul.Dyadic (level)
open ZeroTilt (pairs tags tag expected)
open SingleRun (mesh Trace)
open Adaptive (cfg)
open Population (ell r)
open PackedFourier (Ticket Chain trace live)
variable {m d k : ℕ} {z : Adaptive} {a : RunClock.Config} {c : Counts}
  {u v t : Edge} {b : List ℕ} {ls us vs : List (List ℕ)}

open ZeroTilt (Aligned Aligneds SizedTickets)

/-- The actual mesh interval and its original prescribed trace are attached to
each group. This is stronger than the anonymous alignment in Timed. -/
def Stamped (z : Adaptive) : {ts : List Ticket} → {F G : Shapes s} →
    Chain s n ts F G → Prop
  | _,_,_,.done => True
  | _,_,_,@Chain.step _ _ k _ bs _ _ _ _ _ _ g tail =>
    (∀ hn : 257 ≤ n, ∃ b ∈ mesh n, Aligned (logTrace hn z k) b ⟨k,bs⟩ ∧
      Tested (cfg n z) (blocks n b) g) ∧ Stamped z tail

structure Run (z : Adaptive) (T : Trace s n (z.M n)) (ls : List (List ℕ))
    (π : Split m s k) (E : Shapes k) (U : Shapes m) where
  tickets : List Ticket
  endpoint : Shapes s
  survives : live endpoint
  follows : List.Forall₂ (Aligned T) ls tickets
  recorded : trace tickets = ls.map T.group
  width : SizedTickets n tickets
  path : Chain m n tickets U (π.join endpoint E)
  tested : Timed z path
  stamp : ∀ hn : 257 ≤ n, T = logTrace hn z s → Stamped z path

private theorem same_labels {b : List ℕ} {bs : List (List Job)} (T : Trace s n (z.M n))
    (h : bs.flatten.map tag = (blocks n b).flatMap (tags T)) :
    PackedBranch.batches bs = T.group b := by
  rw [blocks,ZeroTilt.tags_merge,BlockVariance.parts_flat
    (Nat.pow_pos (Population.ell_pos n))] at h
  have eq := ZeroTilt.tags_batches T b h
  rw [List.flatten_eq_flatMap,List.map_flatMap] at eq
  exact eq

def assemble (hn : 257 ≤ n) (hs : 0 < s) (T : Trace s n (z.M n))
    (π : Split m s k) (E : Shapes k)
    (ls : List (List ℕ)) {u : Edge} {c : Counts}
    (h : Road (cfg n z) (ls.flatMap (blocks n)) u v)
    (small : u.h ≤ n) (w : State s c)
    (ok : ∀ b ∈ ls, b ∈ mesh n)
    (e : Logged (cfg n z) T (ls.flatMap (pairs n)) c) :
    Run z T ls π E (π.join (pose w u) E) := by
  match ls with
  | [] =>
    change Road (cfg n z) [] u v at h
    cases h
    exact ⟨[],_,pose_live _ _,.nil,rfl,by simp [SizedTickets],.done,trivial,fun _ _ => trivial⟩
  | b::ls =>
    rw [List.flatMap_cons] at h e
    let t := Road.split (blocks n b) (ls.flatMap (blocks n)) h
    let here := t.2.1
    let rest := t.2.2
    have front := e.split.1
    have back := e.split.2
    have mem := ok b List.mem_cons_self
    rw [← merged_blocks] at front
    let f := layouts here small T w hn front
    let r : {w' : State s (finish (cfg n z) c (pairs n b)) // f.endpoint = pose w' t.1} := by
      rw [← merged_blocks];exact f.next
    have same : f.tasks.flatten.map tag = (blocks n b).flatMap (tags T) := f.same
    have eq := same_labels (z:=z) T same
    have align : Aligned T b ⟨s,f.tasks⟩ := ⟨rfl,eq,_,_,⟨f.data⟩⟩
    let y : Run z T ls π E (π.join f.endpoint E) := by
      rw [r.property]
      exact assemble hn hs T π E ls rest (here.valid.smaller.trans small) r.val
        (fun b hb => ok b (List.mem_cons_of_mem _ hb)) back
    let g := reserve T hn hs mem f.data f.seen
    refine ⟨⟨s,f.tasks⟩::y.tickets,y.endpoint,y.survives,.cons align y.follows,?_,?_,
      .step π E g.val y.path,?_,?_⟩
    · change PackedBranch.batches f.tasks :: trace y.tickets = T.group b :: _
      rw [align.2.1,y.recorded]
    · intro i hi
      rcases List.mem_cons.mp hi with rfl|hi
      · exact f.width
      · exact y.width i hi
    · exact ⟨⟨T,b,mem,align,g.property⟩,y.tested⟩
    · intro hn eq
      exact ⟨fun h => ⟨b,mem,eq ▸ align,g.property⟩,y.stamp hn eq⟩

end ThinMatmul.LiveCap.Computed
