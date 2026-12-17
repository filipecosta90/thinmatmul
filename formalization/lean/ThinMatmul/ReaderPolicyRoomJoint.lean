import ThinMatmul.ReaderPolicyRoomProduct

/-!
# The rounding allowance on the concrete padded windows

No compatibility hypothesis between the choices of labels at successive
windows is needed. The bound holds along any sequence of fixed labels.
-/
namespace ThinMatmul.ReaderPolicy
open Lean.Grind BlockVariance BlockVariance.Reader ReaderResidue
universe u
variable {K : Type u} [CommRing K] {N : Nat}

namespace DyadicBlock.Dual

theorem counts (b b₀ r : Nat) (hn : 4 ≤ N) (hr : 2^b ≤ N)
    (short : r ≤ Population.ell N) (ts : List (Fin (stride b b₀)))
    (s : Setup (make K b (bandList b₀ r) (by omega) hr (entries b₀ r hn hr short ts)))
    (q : Word _) : Charts.Small q (s.charts q) := by
  apply s.charts_small q hn
  intro a i
  have initial : N^92 ≤ least (a.shape (i.label q)) := by
    obtain ⟨z,hz,rfl⟩ := List.mem_map.mp (occurs K i)
    obtain ⟨_,_,rfl⟩ := List.mem_map.mp hz
    exact Nat.le_min.mpr ⟨Nat.le_refl _,Nat.le_refl _⟩
  have entry : Entry b b₀ r (a.shape (i.label q)) := by
    obtain ⟨z,hz,rfl⟩ := List.mem_map.mp (occurs K i)
    exact entries_ok b₀ r hn hr short ts z hz
  exact ⟨initial,entry_pos entry (Nat.lt_of_lt_of_le (Nat.pow_pos (by omega)) initial),
    window_slots b b₀ r hn hr short _ i⟩

/-- One label tuple and one physical window, with all its local axes. -/
structure Slice (K : Type u) [CommRing K] (N d : Nat) where
  b : Nat
  b₀ : Nat
  r : Nat
  hn : 4 ≤ N
  hr : 2^b ≤ N
  short : r ≤ Population.ell N
  ts : List (Fin (stride b b₀))
  len : ts.length = 2*d
  s : Setup (make K b (bandList b₀ r) (by omega) hr (entries b₀ r hn hr short ts))
  q : Word (make K b (bandList b₀ r) (by omega) hr (entries b₀ r hn hr short ts))

namespace Slice
variable {d : Nat} (z : Slice K N d)

def account : Retention N :=
  Charts.account z.q (z.s.charts z.q)
    (counts _ _ _ z.hn z.hr z.short z.ts z.s z.q)

theorem initial : z.account.initial = z.s.baseSize := z.s.flat z.q

theorem kept : z.account.kept = Charts.kept z.q (z.s.charts z.q) := rfl

theorem size : z.account.roots = 2*d := by
  change (make K z.b (bandList z.b₀ z.r) (by have := z.hn; omega)
    z.hr (entries z.b₀ z.r z.hn z.hr z.short z.ts)).length = _
  rw [make_size,entries,List.length_map,z.len]

theorem total (zs : List (Slice K N d)) :
    ((zs.map Slice.account).map Retention.roots).sum = zs.length*(2*d) := by
  induction zs with
  | nil => simp
  | cons z zs ih =>
    rw [List.map_cons,List.map_cons,List.sum_cons,z.size,ih,List.length_cons,Nat.succ_mul zs.length,
      Nat.add_comm]

theorem joint (zs : List (Slice K N d)) (hn : 4 ≤ N) (hd : d ≤ N^5)
    (few : zs.length ≤ 2*N) :
    let initial := (zs.map (fun z => z.s.baseSize)).prod
    let kept := (zs.map (fun z => Charts.kept z.q (z.s.charts z.q))).prod
    N^50*(initial-kept) < initial := by
  have bound : ((zs.map Slice.account).map Retention.roots).sum ≤ 4*d*N := by
    rw [total]
    apply Nat.le_trans (Nat.mul_le_mul_right _ few)
    exact Nat.le_of_eq (by grind)
  have h := Retention.all_windows (zs.map Slice.account) (by omega) hd bound
  simp only [List.map_map,Function.comp_def,initial,kept] at h
  exact h

end Slice
end DyadicBlock.Dual
end ThinMatmul.ReaderPolicy
