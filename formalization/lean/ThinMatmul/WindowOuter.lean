import ThinMatmul.WindowCarrierMap
import ThinMatmul.WindowAddresses
import ThinMatmul.WindowScore

/-!
# A common outer grade on physical readers

Move the spare addresses outside the reader coordinates. This
bijection preserves the slot counts and the whole law of the outer
grade. Local choices of residue classes do not enter the calculation.
-/
namespace ThinMatmul.WindowPower.Carrier
open Lean.Grind SpareCopies
universe u
variable {K : Type u} [CommRing K] {r : Nat} (h : Nat) (a : List (Factor K)) (e : digits a = r)

def collect (z : cells h a) : Carrier h r (coords a) := Partition.along h a e id z

def scatter (z : Carrier h r (coords a)) : cells h a :=
  position h a (cast (congrArg (addresses h) e.symm) z.1) z.2

theorem scatter_collect (z : cells h a) : scatter h a e (collect h a e z) = z := by
  subst r
  exact position_unpack a z

theorem collect_scatter (z : Carrier h r (coords a)) : collect h a e (scatter h a e z) = z := by
  subst r
  exact unpack_position a z.1 z.2

end ThinMatmul.WindowPower.Carrier

namespace ThinMatmul.BlockVariance.Reader
open Lean.Grind Std WindowShear WindowPower GradedMoments WeightedScan
attribute [local instance] Semiring.natCast
universe u v
variable {K : Type u} [CommRing K] {N d k b B : Nat}

section Schedule
variable (h : Nat) (l : List (Reader K N))

theorem carrier_digits : SpareCopies.digits (factors (roots l)) = l.length := by
  rw [SpareCopies.digits_eq,factors,List.length_map,roots,List.length_map]

def carrier : Schedule (Carrier h l.length (Space l)) where
  entries := (slots h (roots l)).entries.map (Carrier.collect h _ (carrier_digits l))
  covers z := List.mem_map.mpr ⟨_,(slots h (roots l)).covers (Carrier.scatter h _ (carrier_digits l) z),
    Carrier.collect_scatter h _ (carrier_digits l) z⟩

theorem carrier_nd : (carrier h l).entries.Nodup := by
  apply List.Pairwise.map _ _ (slots_distinct h l)
  intro i j ne eq
  have e := congrArg (Carrier.scatter h _ (carrier_digits l)) eq
  rw [Carrier.scatter_collect,Carrier.scatter_collect] at e
  exact ne e

theorem carrier_size : (carrier h l).size = (slots h (roots l)).size := List.length_map _

def carrierEq : DecidableEq (Carrier h l.length (Space l)) := fun x y =>
  match cellEq h l (Carrier.scatter h _ (carrier_digits l) x)
      (Carrier.scatter h _ (carrier_digits l) y) with
  | isTrue eq => isTrue (by
      have e := congrArg (Carrier.collect h _ (carrier_digits l)) eq
      rw [Carrier.collect_scatter,Carrier.collect_scatter] at e
      exact e)
  | isFalse ne => isFalse fun e => ne (congrArg _ e)

end Schedule

variable (A : Type v) [Field A] [LE A] [LT A] [LawfulOrderLT A]
    [IsLinearOrder A] [OrderedRing A] (h : Nat) (l : List (Reader K N))

def globalGrade := centered A l ∘ coordLabels (roots l)

theorem outer_law (hn : 2 ≤ N) (hk : 0 < k)
    (bands : List Nat) (short : bands.length ≤ k^2)
    (same : (moves l).Perm (blockMoves d b bands))
    (flat : ∀ x, multiplicity (roots l) x = B) :
    Distributed (fun z : Carrier h l.length (Space l) =>
      scale A N (2*k) * (globalGrade A l ∘ Prod.snd) z)
      (gap A N d) (carrier h l).entries := by
  have law := slots_distributed l (by omega : 0 < N) (by omega : 0 < 2*k)
    (block_variance (A:=A) l bands short same) h flat
  apply reindex law (Carrier.collect h _ (carrier_digits l))
  intro z
  simp only [Carrier.collect,Partition.along,id_eq,globalGrade,Function.comp_apply,labels_unpack]

theorem outer_moment (hn : 2 ≤ N) (hk : 0 < k)
    (bands : List Nat) (short : bands.length ≤ k^2)
    (same : (moves l).Perm (blockMoves d b bands))
    (flat : ∀ x, multiplicity (roots l) x = B) (hd : 0 < d)
    (E : Exponential A) (localExp : LocalBounds E) (sign : Bool) :
    mass (Cutoff.signed (fun z : Carrier h l.length (Space l) =>
      scale A N (2*k) * (globalGrade A l ∘ Prod.snd) z) sign) E (carrier h l).entries ≤
      ((carrier h l).size:A) * E.e (gap A N d) :=
  signed_moment E localExp (Std.le_of_lt (Window.Split.gap_pos (by omega) hd))
    (outer_law A h l hn hk bands short same flat) sign

theorem outer_cap (hn : 2 ≤ N) (hk : 0 < k) (hd : 0 < d) (sign : Bool)
    (z : Carrier h l.length (Space l)) :
    Cutoff.score (fun y => scale A N (2*k) * (globalGrade A l ∘ Prod.snd) y)
      (gap A N d) sign z ≤ (Stage.scoreFactor l:A) * gap A N d :=
  WindowScore.scaled (by omega : 0 < N) (by omega : 0 < 2*k) hd (globalGrade A l ∘ Prod.snd) z
    ((WindowScore.outer l (coordLabels (roots l) z.2)).raise (Nat.le_add_right _ l.length)) sign

/-- After concatenating any number of windows, insert a single
outer interval and test it on the same physical slots. -/
theorem outer_bands {P : Nat} (hn : 2 ≤ N) (hk : 0 < k)
    (bands : List Nat) (short : bands.length ≤ k^2)
    (same : (moves l).Perm (blockMoves d b bands))
    (flat : ∀ x, multiplicity (roots l) x = B) (hd : 0 < d)
    (E : Exponential A) (localExp : LocalBounds E)
    (t : Tape K P ((globalGrade A l ∘ Prod.snd) : Carrier h l.length (Space l) → A))
    (inner : Moments t.inner (carrier h l) (gap A N d) N E)
    (cap : Bounded t.inner N (gap A N d) ((Stage.scoreFactor l:A)*gap A N d)) :
    let all := t.bands (2*k) (by omega)
    Moments all (carrier h l) (gap A N d) N E ∧
      Bounded all N (gap A N d) ((Stage.scoreFactor l:A)*gap A N d) := by
  constructor
  · intro a ha
    rcases List.mem_cons.mp ha with rfl | hi
    · exact outer_moment A h l hn hk bands short same flat hd E localExp
    · exact inner a hi
  · intro a ha
    rcases List.mem_cons.mp ha with rfl | hi
    · exact outer_cap A h l hn hk hd
    · exact cap a hi

end ThinMatmul.BlockVariance.Reader
