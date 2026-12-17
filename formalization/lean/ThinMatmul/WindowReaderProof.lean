import ThinMatmul.WindowLaws
import ThinMatmul.ReaderResidueHistory

/-!
# Reader blocks with tensor expansion and storage

On a fixed layout the same list of sparse rows has three uses. It
evaluates the requested map, defines the weighted storage tests, and
indexes the short list for every tensor power. All time endpoints and
all spare addresses are counted.
-/
namespace ThinMatmul.Window.Split
open Lean.Grind Std ThinMatmul.Layer ThinMatmul.WindowShear ThinMatmul.GradedMoments
open ThinMatmul.WeightedScan ThinMatmul.GradedExpansion ThinMatmul.SpareCopies
open ThinMatmul.ReaderResidue (Digits Shape History)
open ThinMatmul.BlockVariance (gap bits normalize_gap)
open ThinMatmul.WindowPower (Tape cacheSlots visits checked Tuple cache power)
open ThinMatmul.ScanCost (cutoff)
attribute [local instance] Semiring.natCast
universe u v
variable {K : Type u} [CommRing K] {A : Type v} [Field A] [LE A] [LT A]
    [LawfulOrderLT A] [IsLinearOrder A] [OrderedRing A] {N m d τ B : Nat}
    {D : Digits N m} {p : D.Labels → Shape N}

def splits (K : Type u) [CommRing K] (f : {f : History D // f.Fits p}) :=
  fromFibers K (f.val.fibers f.property)

variable (bias : Bias A) (h : Nat) (hN : 2 ≤ N) (ls : List (List (Split K p)))

def bands (ht : 0 < τ) := Tape.intervals (readers bias h hN ls) τ ht

theorem times (ht : 0 < τ) :
    visits (bands bias h hN ls ht) = (rows bias h hN ls).length + 1 + 16*ls.length := by
  rw [bands,Tape.interval_visits]
  have eq (c : Chunks K A h p) (hc : c ∈ readers bias h hN ls) :
      (Program.steps c.inside).length + c.inside.length = 16 := by
    obtain ⟨b,_,rfl⟩ := List.mem_map.mp hc
    erw [reader,widenProgram_depth,WindowShear.blocks_depth]
    rfl
  rw [List.map_congr_left (fun c hc => eq c hc),List.map_const',List.sum_replicate_nat,
    readers,List.length_map,Nat.mul_comm _ 16]
  rfl

theorem laws (ht : 0 < τ) (hd : 0 < d) (flat : ∀ x, (p x).schedule.size = B)
    (small : variance (bits A D.moves) ≤ (d:A)*(τ:A)^2) :
    ∀ b ∈ bands bias h hN ls ht, Distributed (b.z N) (gap A N d) (places h p).entries := by
  have hn : 0 < N := by omega
  apply Tape.interval_scores _ _ _ (fun i q =>
    Distributed (fun s => BlockVariance.scale A N i * q s) (gap A N d) (places h p).entries)
  · exact outer_law h hN hn ht flat small
  · intro c hc a ha
    obtain ⟨b,_,rfl⟩ := List.mem_map.mp hc
    obtain ⟨w,hw,rfl⟩ := widenProgram_mem (fit hN) ha
    exact inner_law bias h [root hN b] hn (by simp; omega) w hw

theorem gap_pos (hn : 0 < N) (hd : 0 < d) : 0 < gap A N d := by
  have g := normalize_gap (A:=A) hn d
  have a := OrderedRing.pos_natCast_of_pos (R := A) _ hd
  have b : 0 ≤ (N:A) := OrderedRing.natCast_nonneg
  apply Classical.byContradiction
  intro h
  have q := OrderedRing.mul_le_mul_of_nonneg_right (show gap A N d ≤ 0 by grind) b
  have r := OrderedRing.mul_le_mul_of_nonneg_right q b
  grind

variable [DecidableLE A]

theorem storage (ht : 0 < τ) (hd : 0 < d) (flat : ∀ x, (p x).schedule.size = B)
    (small : variance (bits A D.moves) ≤ (d:A)*(τ:A)^2)
    (t : Nat) (E : Exponential A) (localExp : LocalBounds E) :
    let γ := gap A N d
    let keep := cacheSlots (bands bias h hN ls ht) (places h p) t γ N
    (keep.length:A) ≤ (((rows bias h hN ls).length + 1 + 16*ls.length:Nat):A) *
      2 * ((places h p).size:A)^t * E.e (-(2*(t:A)*γ)) := by
  have pos := gap_pos (A := A) (show 0 < N by omega) hd
  have bound := WindowPower.cacheSlots_bound _ (places h p) t _ N E localExp
    (Std.le_of_lt pos) (laws bias h hN ls ht hd flat small)
  rw [times] at bound
  exact bound

theorem expansion (ht : 0 < τ) (hd : 0 < d) (t : Nat) (s : Tuple (Physical h p) t) :
    let fs := rows bias h hN ls
    let bs := bands bias h hN ls ht
    let γ := gap A N d
    let terms := (checked fs bs t γ N).expand fs.length s
    terms.length ≤ 2^t * (2*(fs.length*(N^5*N^192))+1)^
      (t+cutoff (6*t*d*(τ+16*ls.length)) N) ∧
    (∀ z ∈ terms, z.depth = 0 ∨ (z.depth,z.slot) ∈ cacheSlots bs (places h p) t γ N) ∧
    ∀ (x : Tuple (Physical h p) t → K) (y : K),
      Plan.sumOn terms (fun z => cache fs t x z.depth z.slot * (z.coeff * y)) =
        power (Layer.run fs) t x s * y := by
  have hn : 0 < N := by omega
  have e := WindowPower.block_expansion _ (readers_eight bias h hN ls) (places h p)
    t τ ht _ hn (gap_pos (A:=A) hn hd) (normalize_gap hn d) s
  rw [show (readers bias h hN ls).length = ls.length from List.length_map _] at e
  exact e

end ThinMatmul.Window.Split
