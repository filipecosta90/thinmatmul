import ThinMatmul.ReaderPolicyRoomTotals

/-!
# Counting discarded physical addresses

The list of discarded addresses is the complement of the image
of the final chart. It contains every earlier remainder exactly once.
The bound applies to each word separately, before averaging.
-/
namespace ThinMatmul.ReaderPolicy
open Lean.Grind BlockVariance BlockVariance.Reader ReaderResidue
universe u
variable {K : Type u} [CommRing K] {N : Nat}
    {l : List (Reader K N)} {a : Reader K N}

namespace Snapshot
variable {p : Shape N} (z : Snapshot p)

def remainders := p.schedule.entries.filter (fun i => !(z.chart.get i).isSome)

theorem remainders_nd : z.remainders.Nodup :=
  p.schedule_nd.sublist List.filter_sublist

theorem mem_remainders (i : p.Point) : i ∈ z.remainders ↔ z.Miss i := by
  rw [remainders,List.mem_filter,and_iff_right (p.schedule.covers i),Miss]
  cases z.chart.get i <;> simp

theorem retained :
    (p.schedule.entries.filter (fun i => (z.chart.get i).isSome)).Perm
      (z.now.schedule.entries.map z.chart.put) := by
  have nd : (z.now.schedule.entries.map z.chart.put).Nodup :=
    List.Pairwise.map z.chart.put (fun i j ne eq =>
      ne (Option.some.inj ((z.chart.left i).symm.trans
        ((congrArg z.chart.get eq).trans (z.chart.left j))))) z.now.schedule_nd
  apply (List.perm_ext_iff_of_nodup (p.schedule_nd.sublist List.filter_sublist) nd).mpr
  intro i
  rw [List.mem_filter,List.mem_map,and_iff_right (p.schedule.covers i),
    Option.isSome_iff_exists]
  constructor
  · rintro ⟨j,e⟩; exact ⟨j,z.now.schedule.covers _,z.chart.right i j e⟩
  · rintro ⟨j,_,rfl⟩; exact ⟨j,z.chart.left j⟩

theorem remainder_count : z.now.schedule.size + z.remainders.length = p.schedule.size := by
  have e := (List.filter_append_perm (fun i => (z.chart.get i).isSome)
    p.schedule.entries).length_eq
  rw [List.length_append,z.retained.length_eq,List.length_map] at e
  exact e

end Snapshot

namespace Setup
variable (s : Setup l) (i : Cursor a l) (q : Word l)

theorem all_remainders (j : (a.shape (i.label q)).Point) :
    j ∈ (s.snapshot i q a.m).remainders ↔
      ∃ t ≤ a.m, (s.snapshot i q t).Miss j := by
  rw [Snapshot.mem_remainders]
  constructor
  · intro h; exact ⟨a.m,Nat.le_refl _,h⟩
  · rintro ⟨t,le,h⟩
    exact Snapshot.stays (s.full i q) (s.full_fits i q) (i.label q) t _ j h le

theorem final_shape : (s.snapshot i q a.m).now = s.current i q a.m := by
  by_cases h : a.m = 0
  · rw [h]; rfl
  · exact s.chart_now i ⟨a.m-1,by omega⟩ q _ (by simp; omega)

theorem absolute_loss (hn : 4 ≤ N) (initial : N^92 ≤ least (a.shape (i.label q)))
    (ht : a.m ≤ 4*N^2) :
    N^91 * (s.snapshot i q a.m).remainders.length ≤
      N^10 * (a.shape (i.label q)).schedule.size := by
  have e := (s.snapshot i q a.m).remainder_count
  rw [s.final_shape i q] at e
  have eq : (s.snapshot i q a.m).remainders.length =
      (a.shape (i.label q)).schedule.size - (s.current i q a.m).schedule.size := by omega
  rw [eq]
  exact (s.cost_window i q hn initial ht).2.2

theorem relative_loss (hn : 4 ≤ N) (initial : N^92 ≤ least (a.shape (i.label q)))
    (ht : a.m ≤ 4*N^2) (pos : 0 < (a.shape (i.label q)).schedule.size) :
    N^80 * (s.snapshot i q a.m).remainders.length < (a.shape (i.label q)).schedule.size := by
  have h := Nat.mul_le_mul_left (N^80) (s.absolute_loss i q hn initial ht)
  rw [← Nat.mul_assoc,Nat.mul_comm (N^80),Nat.mul_assoc,← Nat.mul_assoc (N^80),
    ← Nat.pow_add] at h
  apply Nat.lt_of_mul_lt_mul_left (a := N^91)
  exact Nat.lt_of_le_of_lt h (Nat.mul_lt_mul_of_pos_right
    (Nat.pow_lt_pow_right (by omega) (by decide)) pos)

end Setup

namespace DyadicBlock
open ReaderResidue (stride)

theorem entry_pos {b b₀ r : Nat} {p : Shape N} (entry : Entry b b₀ r p)
    (both : 0 < least p) : 0 < p.schedule.size := by
  have d : p.d ≤ p.L := by
    rw [entry.1,entry.2.1,stride]
    exact Nat.pow_le_pow_right (by decide) (by omega)
  obtain ⟨v,w⟩ := Nat.le_min.mp both
  let point : p.Point :=
    (⟨0,v⟩,⟨0,w⟩,⟨⟨p.t.val,Nat.lt_of_lt_of_le p.t.isLt d⟩,Fin.ext (Nat.mod_eq_of_lt p.t.isLt)⟩)
  exact List.length_pos_of_mem (p.schedule.covers point)

theorem Dual.rounding (b b₀ r : Nat) (hn : 4 ≤ N) (hr : 2^b ≤ N)
    (short : r ≤ Population.ell N) (ts : List (Fin (stride b b₀)))
    (s : Setup (make K b (bandList b₀ r) (by omega) hr (entries b₀ r hn hr short ts)))
    (i : Cursor a (make K b (bandList b₀ r) (by omega) hr (entries b₀ r hn hr short ts)))
    (q : Word _) :
    N^80 * (s.snapshot i q a.m).remainders.length < (a.shape (i.label q)).schedule.size := by
  have initial : N^92 ≤ least (a.shape (i.label q)) := by
    obtain ⟨z,hz,rfl⟩ := List.mem_map.mp (occurs K i)
    obtain ⟨_,_,rfl⟩ := List.mem_map.mp hz
    exact Nat.le_min.mpr ⟨Nat.le_refl _,Nat.le_refl _⟩
  have entry : Entry b b₀ r (a.shape (i.label q)) := by
    obtain ⟨z,hz,rfl⟩ := List.mem_map.mp (occurs K i)
    exact entries_ok b₀ r hn hr short ts z hz
  exact s.relative_loss i q hn initial (window_slots b b₀ r hn hr short _ i)
    (entry_pos entry (Nat.lt_of_lt_of_le (Nat.pow_pos (by omega)) initial))

end DyadicBlock
end ThinMatmul.ReaderPolicy
