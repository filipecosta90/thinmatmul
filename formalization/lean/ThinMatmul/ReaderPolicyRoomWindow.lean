import ThinMatmul.ReaderPolicyRoomPath
import ThinMatmul.PopulationParameters

/-!
# Guard feasibility for the padded dyadic reader

A window begins at length 2^(b₀+r) and ends at length 2^b₀.
Each residue modulo the smallest stride gives a separate part.
Every read on a path following the two-move rule passes the
size and divisibility checks. This holds for either choice of
shared axis at every active split.
-/
namespace ThinMatmul.ReaderPolicy
open Lean.Grind BlockVariance BlockVariance.Reader ReaderResidue
open ThinMatmul.Dyadic (Pair Path)
universe u
variable {K : Type u} [CommRing K] {N : Nat}
    {l : List (Reader K N)} {a : Reader K N}

namespace DyadicBlock

def bandList (b₀ r : Nat) := (List.range' b₀ r).reverse

def itinerary (b b₀ r : Nat) := (bandList b₀ r).flatMap (visitsIn b)

theorem itin_path (b b₀ r : Nat) :
    Path (itinerary b b₀ r).reverse (2^b₀) (2^(b₀+r)) := by
  induction r with
  | zero => exact .nil _
  | succ r ih =>
    have h := Dyadic.band_path (Dyadic.visits_pos (b₀+r) b) (Dyadic.stride_pos (b₀+r) b)
      (Dyadic.visits (b₀+r) b)
    rw [Nat.add_mul,(Dyadic.stride_spec _ _).1,← Nat.mul_two,← Nat.pow_succ] at h
    unfold itinerary bandList
    rw [List.range'_1_concat,List.reverse_append,List.reverse_singleton,
      List.singleton_append,List.flatMap_cons,List.reverse_append,visitsIn,List.reverse_reverse]
    exact ih.append h

theorem itin_divides (b b₀ r : Nat) (p : Pair) (h : p ∈ itinerary b b₀ r) :
    stride b b₀ ∣ p.h := by
  obtain ⟨t,ht,hp⟩ := List.mem_flatMap.mp h
  obtain ⟨j,_,rfl⟩ := List.mem_range'.mp (List.mem_reverse.mp ht)
  rw [(Dyadic.band_range (List.mem_reverse.mp hp)).2.2,
    (Dyadic.stride_spec _ _).2,← stride_formula]
  exact stride_divides _ (by omega)

theorem small_span (hn : 4 ≤ N) {r : Nat} (short : r ≤ Population.ell N) : 2^r ≤ 2*N := by
  have h := Nat.log2_self_le (show N-1 ≠ 0 by omega)
  have u := Nat.pow_le_pow_right (n := 2) (by decide) short
  rw [Population.ell,Nat.pow_succ] at u
  omega

/-- The two axes may be any initial segments of the reserved ones. -/
def entryShape {b : Nat} (b₀ r : Nat) (hn : 4 ≤ N) (hr : 2^b ≤ N)
    (short : r ≤ Population.ell N)
    (t : Fin (stride b b₀)) (v w : Nat) (hv : v ≤ N^92) (hw : w ≤ N^92) : Shape N where
  d := stride b b₀
  L := 2^(b₀+r)
  v := v
  w := w
  positive := stride_pos _ _
  t := t
  length := by
    have hn' : 2 ≤ N := by omega
    have hl : 2^r ≤ N^2 :=
      Nat.le_trans (small_span hn short) (by rw [Nat.pow_two]; exact Nat.mul_le_mul_right _ hn')
    have h := window_length (b₀ := b₀) (ℓ := r) b (Nat.le_refl _)
      (Nat.pow_le_pow_right (n := 2) (by decide) (Nat.le_succ (b₀+r)))
    exact Nat.le_trans h (Nat.mul_le_mul_right _ (monomial_bound hn' hr hl))
  first := Nat.le_trans hv (Nat.pow_le_pow_right (by omega) (by decide))
  second := Nat.le_trans hw (Nat.pow_le_pow_right (by omega) (by decide))

def Entry (b b₀ r : Nat) (z : Shape N) :=
  z.d = stride b b₀ ∧ z.L = 2^(b₀+r) ∧ cap z ≤ N^92

theorem entryShape_ok {b : Nat} (b₀ r : Nat) (hn : 4 ≤ N) (hr : 2^b ≤ N)
    (short : r ≤ Population.ell N)
    (t : Fin (stride b b₀)) (v w : Nat) (hv : v ≤ N^92) (hw : w ≤ N^92) :
    Entry b b₀ r (entryShape b₀ r hn hr short t v w hv hw) :=
  ⟨rfl,rfl,Nat.max_le.mpr ⟨hv,hw⟩⟩

def entries {b : Nat} (b₀ r : Nat) (hn : 4 ≤ N) (hr : 2^b ≤ N)
    (short : r ≤ Population.ell N) (ts : List (Fin (stride b b₀))) : List (Shape N) :=
  ts.map fun t => entryShape b₀ r hn hr short t (N^92) (N^92) (Nat.le_refl _) (Nat.le_refl _)

theorem entries_ok {b : Nat} (b₀ r : Nat) (hn : 4 ≤ N) (hr : 2^b ≤ N)
    (short : r ≤ Population.ell N) (ts : List (Fin (stride b b₀))) :
    ∀ z ∈ entries b₀ r hn hr short ts, Entry b b₀ r z := by
  intro z h
  obtain ⟨_,_,rfl⟩ := List.mem_map.mp h
  exact entryShape_ok _ _ _ _ _ _ _ _ _ _

end DyadicBlock

namespace Setup
open DyadicBlock (itinerary itin_path itin_divides four Entry small_span)

variable (s : Setup l) (i : Cursor a l) (q : Word l)

/-- The induction over the dyadic visits also proves the exact
outgoing length, irrespective of the ordinary and exchange choices. -/
theorem window_guard (b b₀ r : Nat) (hn : 4 ≤ N) (short : r ≤ Population.ell N)
    (entry : Entry b b₀ r (a.shape (i.label q)))
    (digits : a.D.moves = (itinerary b b₀ r).flatMap four)
    (v : s.Follows i q (itinerary b b₀ r)) :
    (∀ (k : Fin a.m) (f : Frame Nat), s.source i k q = some f →
      s.Room i k f (s.current i q k.val)) ∧
    (s.current i q a.m).L = 2^b₀ := by
  have div : ∀ p ∈ (itinerary b b₀ r).reverse, (a.shape (i.label q)).d ∣ p.h := by
    rw [entry.1]
    exact fun p hp => itin_divides b b₀ r p (List.mem_reverse.mp hp)
  have ratio : 2^(b₀+r) ≤ (2*N)*2^b₀ := by
    rw [Nat.pow_add,Nat.mul_comm]
    exact Nat.mul_le_mul_right _ (small_span hn short)
  have h := s.along_path i q (itin_path b b₀ r) []
    (by rw [List.reverse_reverse,List.append_nil]; exact digits)
    (by rw [List.reverse_reverse]; exact v) hn entry.2.2 entry.2.1 div ratio
  have len := congrArg List.length digits
  rw [DyadicBlock.by_index,List.length_ofFn,DyadicBlock.length_four] at len
  rw [List.reverse_reverse,← len] at h
  exact ⟨fun k => h.1 k (Nat.zero_le _) (by rw [Nat.zero_add]; exact k.isLt),h.2⟩

end Setup

namespace DyadicBlock.Dual

theorem feasible (b b₀ r : Nat) (hn : 4 ≤ N) (hr : 2^b ≤ N) (short : r ≤ Population.ell N)
    (ps : List (Shape N)) (entry : ∀ z ∈ ps, Entry b b₀ r z)
    (s : Setup (make K b (bandList b₀ r) (by omega) hr ps))
    (i : Cursor a (make K b (bandList b₀ r) (by omega) hr ps)) (q : Word _)
    (v : s.Follows i q (itinerary b b₀ r)) :
    (∀ (k : Fin a.m) (f : Frame Nat), s.source i k q = some f →
      ∃ c, s.pick i k q = some c) ∧ (s.current i q a.m).L = 2^b₀ := by
  have digits : a.D.moves = (itinerary b b₀ r).flatMap four := by
    obtain ⟨_,_,rfl⟩ := List.mem_map.mp (occurs K i)
    exact (chronological _ _ hr).trans (dual_four _ _)
  have initial : Entry b b₀ r (a.shape (i.label q)) := by
    obtain ⟨z,hz,rfl⟩ := List.mem_map.mp (occurs K i)
    exact entry z hz
  have g := s.window_guard i q b b₀ r hn short initial digits v
  exact ⟨fun k f h => ⟨_,s.live i k q f h (g.1 k f h)⟩,g.2⟩

end DyadicBlock.Dual
end ThinMatmul.ReaderPolicy
