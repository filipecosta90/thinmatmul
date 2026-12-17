import Adaptive
import LiveLayouts

/-! Keep the witness of each block through concatenation of groups. -/
namespace ThinMatmul.LiveCap
open Population (ell r)
open ThinMatmul.Dyadic (level Pair)
open SingleRun (Trace mesh)
open PackedBranch (Job Shapes Dots Layouts Pools finalDots loan pools Plan Group Pooled)
open PackedFourier (Ticket)
open BlockVariance (parts)
open RunClock (Counts State)
open ClockPlan (Route At finish Stable)
open ZeroTilt (pairs tags tag expected)
open Adaptive (cfg)
noncomputable section

variable {s n d : ℕ} {a : RunClock.Config} {c : Counts} {z : Adaptive}
  {w : State s c} {F G : Shapes s}
  {ls us vs : List (List ℕ)} {b : List ℕ}
open PackedFourier (Chain trace live)
open MultiState (Split)
open ZeroTilt (Aligned SizedTickets)
open PackedBranch (batches)
open ChainRows (Occurs)
variable {m k : ℕ} {u v : Edge} {ts rs : List Ticket} {E : Shapes m}
  {J U W : Shapes s} {bs : List (List Job)}

def Timed (z : Adaptive) :
    {ts : List Ticket} → {F G : Shapes s} → Chain s n ts F G → Prop
  | _,_,_,.done => True
  | _,_,_,@Chain.step _ _ k _ bs _ _ _ _ _ _ g tail =>
    (∃ T : Trace k n (z.M n), ∃ b ∈ mesh n, Aligned T b ⟨k,bs⟩ ∧ Tested (cfg n z) (blocks n b) g)
      ∧ Timed z tail

theorem Timed.visit {E' : Shapes m} {p : Chain m n ts E E'} {g : Group s (n^50) bs (PackedFourier.loan s n) U W}
    (ok : Timed z p) (seen : Occurs g p) :
    ∃ T : Trace s n (z.M n), ∃ b ∈ mesh n, Aligned T b ⟨s,bs⟩ ∧ Tested (cfg n z) (blocks n b) g := by
  induction seen with
  | head => exact ok.1
  | next _ _ _ _ _ ih => exact ih ok.2

theorem Timed.append {p : Chain s n ts F G} {q : Chain s n rs G J}
    (head : Timed z p) (tail : Timed z q) : Timed z (p.append q) := by
  induction p with
  | done => exact tail
  | step π E g r ih =>
    change Timed z (.step π E g (r.append q))
    exact ⟨head.1,ih head.2 tail⟩

theorem assembled (hn : 257 ≤ n) (hs : 0 < s) (T : Trace s n (z.M n))
    (π : Split m s k) (E : Shapes k)
    (h : Land (cfg n z) (ls.flatMap (blocks n)) u v)
    (small : u.h ≤ n) (w : State s c)
    (ok : ∀ b ∈ ls, b ∈ mesh n)
    (e : Logged (cfg n z) T (ls.flatMap (pairs n)) c) :
    ∃ (ts : List Ticket) (G : Shapes s), live G ∧
      List.Forall₂ (Aligned T) ls ts ∧ trace ts = ls.map T.group ∧
      SizedTickets n ts ∧
      ∃ p : Chain m n ts (π.join (pose w u) E) (π.join G E), Timed z p := by
  induction ls generalizing c u with
  | nil =>
    cases h
    exact ⟨[],_,pose_live _ _,.nil,rfl,by simp [SizedTickets],.done,trivial⟩
  | cons b ls ih =>
    rw [List.flatMap_cons] at h e
    obtain ⟨mid,here,rest⟩ := h.split
    obtain ⟨front,back⟩ := e.split
    have mem := ok b List.mem_cons_self
    rw [← merged_blocks] at front
    obtain ⟨bs,G,width,same,L,test,next⟩ := here.layouts small T w hn front
    rw [merged_blocks] at next
    obtain ⟨w',rfl⟩ := next
    rw [blocks,ZeroTilt.tags_merge,BlockVariance.parts_flat
      (Nat.pow_pos (Population.ell_pos n))] at same
    have eq := ZeroTilt.tags_batches T b same
    rw [List.flatten_eq_flatMap,List.map_flatMap] at eq
    have align : Aligned T b ⟨s,bs⟩ := ⟨rfl,eq,_,_,⟨L⟩⟩
    obtain ⟨ts,G,live',m,tr,size,tail,valid⟩ :=
      ih rest (here.smaller.trans small) w' (fun b hb => ok b (List.mem_cons_of_mem _ hb)) back
    let g := PackedBranch.reserved (n := n) (M := z.M n) (by omega) (z.hm n) (ZeroTilt.prescribed T)
      hs (Population.level_ell n).1 (SingleRun.room_ell hn) (Population.ell_lower n) mem L
    have seen : Tested (cfg n z) (blocks n b) g := by
      unfold g PackedBranch.reserved
      apply tested _ test
    refine ⟨⟨s,bs⟩::ts,G,live',.cons align m,?_,?_,.step π E g tail,?_⟩
    · change batches bs :: trace ts = T.group b :: _
      rw [align.2.1,tr]
    · intro t ht
      rcases List.mem_cons.mp ht with rfl|ht
      · exact width
      · exact size t ht
    · exact ⟨⟨T,b,mem,align,seen⟩,valid⟩

end
end ThinMatmul.LiveCap
