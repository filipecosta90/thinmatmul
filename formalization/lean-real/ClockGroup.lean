import ClockLayouts

/-! Carry the three integer dot dimensions during assembly. The proof
uses the original pooled return law. The executable call uses the
products of job sizes instead of the prototype selected by choice. -/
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

variable {bs : List (List Job)} {xs : List Pools} {H B : ℕ} {V : PackedBranch.Dots}

def returnedDims (jobs : List Job) (H : ℕ) (V : PackedBranch.Dots) : PackedBranch.Dots :=
  fun i => PackedPool.crop H (V i) (PackedBranch.inputs jobs i) (PackedBranch.outputs jobs i)

theorem dims_eq (jobs : List Job) (H : ℕ) (V : PackedBranch.Dots) :
    returnedDims jobs H V = PackedBranch.returned jobs H V := by
  funext i
  rw [returnedDims,PackedBranch.returned,PackedPool.result,(events_spec jobs i).2.2.1,
    (events_spec jobs i).2.2.2]

def group (gap : H < 2^B) :
    {bs : List (List Job)} → {xs : List Pools} → {F G : Shapes s} → {V : PackedBranch.Dots} →
    Layouts s bs xs F G → valid xs → enough H B V xs → Group s H bs V F G
  | _,_,_,_,_,.done,_,_ => .done
  | _,_,_,_,V,@Layouts.step _ j _ x _ _ _ _ P counts tail,ok,fit => by
      have room : Pooled j H V x := by
        refine ⟨ok x List.mem_cons_self,counts,?_⟩
        intro i
        have pos := (PackedPool.positive (ok _ List.mem_cons_self i)).1
        exact Nat.lt_of_lt_of_le (Nat.mul_lt_mul_of_pos_right gap pos) (fit i).1
      refine .step P x room ?_
      rw [← dims_eq]
      refine group gap tail (fun y h => ok y (List.mem_cons_of_mem _ h)) ?_
      intro i
      rw [dims_eq,room.common i]
      exact (fit i).2.2

private theorem move_test {D : PackedBranch.Dots} (h : V = D)
    (e : Group s H bs V F G = Group s H bs D F G)
    (p : Group s H bs D F G) (hp : Tested a ls p) :
    Tested a ls (e.mpr p) := by subst V;exact hp

theorem group_sound (L : Layouts s bs xs F G) (good : marked a ls L)
    (gap : H < 2^B) (ok : valid xs) (fit : enough H B V xs) :
    Tested a ls (group gap L ok fit) := by
  induction L generalizing ls V with
  | done =>
    intro jobs U W x D before after q ok mem
    cases mem
  | @step j bs' x' xs' F' G' J' P count tail ih =>
    cases ls with
    | nil => contradiction
    | cons b ls =>
      change Marked a b P ∧ marked a ls tail at good
      intro jobs U W x D before after q ok mem
      rw [group] at mem
      cases mem with
      | head => exact good.1
      | next _ _ _ _ prev =>
        exact (move_test (dims_eq j H V).symm (congrArg (fun D => Group s H bs' D G' J') (dims_eq j H V).symm) _ (ih good.2 _ _)) prev

def reserve (T : Trace s n (z.M n)) (hn : 257 ≤ n) (hs : 0 < s) (mem : b ∈ mesh n)
    (L : Layouts s bs (eventPools T (blocks n b)) F G) (good : marked (cfg n z) (blocks n b) L) :
    {g : Group s (n^50) bs (PackedFourier.loan s n) F G // Tested (cfg n z) (blocks n b) g} := by
  have gap : n^50 < 2^(s*2^(level n)*ell n^3) := by
    apply Nat.lt_of_le_of_lt (Nat.pow_le_pow_left (Population.ell_lower n) _)
    rw [← Nat.pow_mul,Nat.mul_comm _ 50]
    apply Nat.pow_lt_pow_right (by decide : 1 < 2)
    apply Nat.lt_of_lt_of_le _ (Nat.le_mul_of_pos_left _ (Nat.mul_pos hs (Nat.two_pow_pos _)))
    have g := SingleRun.room_ell hn
    have := Nat.pow_le_pow_left g 2
    rw [Nat.pow_succ]
    exact Nat.mul_lt_mul_of_pos_right (by omega) (by omega)
  have ok : valid (eventPools T (blocks n b)) := by
    intro x hx i
    obtain ⟨l,_,rfl⟩ := List.mem_map.mp hx
    exact (PackedPool.block_stats ((ZeroTilt.prescribed T i).trace (by omega) (z.hm n)) (level n) l).1
  have fit : enough (n^50) (s*2^(level n)*ell n^3) (PackedFourier.loan s n)
      (eventPools T (blocks n b)) := by
    intro i
    rw [eventPools,List.map_map]
    exact (PackedPool.pooled_group (by omega) (z.hm n) (ZeroTilt.prescribed T i) hs
      (Population.level_ell n).1 (SingleRun.room_ell hn) (Population.ell_lower n) mem).1
  exact ⟨group gap L ok fit,group_sound L good gap ok fit⟩

end ThinMatmul.LiveCap.Computed
