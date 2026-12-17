import ClockArchive
import ChainCount
set_option maxHeartbeats 600000
set_option maxRecDepth 4200
namespace ThinMatmul.LiveCap.Computed
open MultiState PackedBranch PackedHistory ClockPlan
open RunClock (State Counts)
open ThinMatmul.Dyadic (Pair)
variable {I J : Type} {s n : ℕ} {F G : Shapes s} {j : Job} {jobs : List Job}

namespace Storage
open PackedFourier (Chain Ticket trace)
open SingleRun (ranks issued ready moves Three)
open Population (r ell)
variable {d μ : ℕ} {ts : List Ticket}

private theorem units_split (ts : List Ticket) :
    (ts.map units).sum = moves (trace ts) + (ts.map (fun t => t.blocks.length)).sum := by
  induction ts with
  | nil => rfl
  | cons t ts ih =>
    simp only [moves,trace,List.map_cons,List.flatten_cons,List.length_append,
      List.sum_cons,units] at ih ⊢
    rw [ih]; omega


def area (n d : ℕ) := 2^(21008*d*(r n*ell n)*ell n)

variable {a : Three n d μ}

theorem path_bill (v : Realization a) :
    chainSlots v.built.path ≤ (6*d+2)*(18*d+4*d*(2*n))*area n d := by
  let ts := v.ts ++ v.us ++ v.vs
  have ge : 257 ≤ n := (show 257 ≤ 513 by decide).trans v.built.hn
  have eq : trace ts = a.lists := v.matchJobs.trace
  have cost := SingleRun.three_counts a ge v.built.hm v.built.hd v.built.hu
  have len : ts.length ≤ 4*d := by
    simpa only [← eq,trace,List.length_map] using cost.2.2.2
  have jobs := (Nat.le_mul_of_pos_right _ (Population.ell_pos n)).trans cost.2.1
  have short : (ts.map (fun t => t.blocks.length)).sum ≤ ts.length*(2*n) := by
    refine List.sum_le_length_nsmul _ (2*n) (fun k hk => ?_) |>.trans ?_
    · obtain ⟨t,mem,rfl⟩ := List.mem_map.mp hk
      exact (Nat.le_mul_of_pos_right _ (Population.ell_pos n)).trans
        ((v.matchJobs.short mem).trans (Nat.mul_le_mul_left _ (Population.mesh_size ge).2.1))
    simp only [List.length_map,smul_eq_mul,le_rfl]
  have unitsSmall : (ts.map units).sum ≤ 18*d+4*d*(2*n) := by
    rw [units_split,eq]
    exact Nat.add_le_add jobs (short.trans (Nat.mul_le_mul_right _ len))
  have ok : ready n (area n d) (trace ts) := by
    rw [eq]
    exact (SingleRun.initial_copies a ge v.built.hm v.built.hd v.built.hu le_rfl).1
  apply (chainSlots_le v.built.path ok).trans
  apply Nat.mul_le_mul_right
  exact Nat.mul_le_mul (by omega) unitsSmall

/-- Fully materialized history tree, with its original validity proof. -/
def cached (hn : 513 ≤ n) (hd : n*r n*ell n ≤ d) (hu : d ≤ n^5)
    (z : Adaptive) :
    {v : Realization (Adaptive.traces hn d z) // Timed z v.built.path ∧
      chainSlots v.built.path ≤ (6*d+2)*(18*d+4*d*(2*n))*area n d} := by
  let q := live_path hn hd hu z
  let p := writeChain q.val.built.path
  let w := {q.val.built with path := p.val}
  let v := {q.val with built := w}
  exact ⟨v,show Timed z p.val from p.property.symm ▸ q.property,path_bill v⟩

theorem stamped (hn : 513 ≤ n) (hd : n*r n*ell n ≤ d) (hu : d ≤ n^5)
    (z : Adaptive) : Stamped z (cached hn hd hu z).val.built.path := by
  let q := stampedPath hn hd hu z
  exact show Stamped z (writeChain q.val.built.path).val from
    (writeChain q.val.built.path).property.symm ▸ q.property.2

end Storage
end ThinMatmul.LiveCap.Computed
