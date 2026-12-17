import ThinMatmul.WindowResetCache

/-!
# Reading the tensor product across changing windows

One common outer grade suffices for the entire list. In particular
no new outer tests, mask or padding are inserted at a change of
residue classes.
-/
namespace ThinMatmul.ReaderPolicy.DyadicBlock.Budget.Block
open Lean.Grind Std BlockVariance BlockVariance.Reader Layer GradedMoments WeightedScan
open WindowPower (Reset Carrier Tuple Tape Table power liftMap checked cacheSlots)
open GradedExpansion (Plan)
attribute [local instance] Semiring.natCast
universe u v
variable {K : Type u} [CommRing K] {A : Type v} [Field A] [LE A] [DecidableLE A] [LT A]
    [LawfulOrderLT A] [IsLinearOrder A] [OrderedRing A] {N d b k t B φ q : Nat}
    {w : Budget K N d b k} (D : w.Block A) (h : Nat)
local instance (h : Nat) (l : List (Reader K N)) :
    DecidableEq (Carrier h l.length (Space l)) := carrierEq h l

theorem exact (c : w.Packets A t) (X : Fin B → Index w h t → K)
    (i : Fin B) (z : Index w (h+1) t) (y : K) :
    D.read h X (D.fill h c X) i z y = D.target h t (X i) z * y := by
  have hn := Nat.lt_of_lt_of_le (by decide : 0 < 2) w.hn
  have pos := Window.Split.gap_pos (A := A) hn w.twice_pos
  have hr := Std.lt_of_lt_of_le pos (Stage.cap_large w.readers hn w.twice_pos)
  have bounded : WindowPower.Bounded (D.tests h) N (gap A N (2*d))
      ((Stage.scoreFactor w.readers:A)*gap A N (2*d)) := by
    intro a ha sign
    rcases List.mem_cons.mp ha with rfl | inner
    · exact outer_cap A (h+1) w.readers w.hn w.hk w.twice_pos sign
    · have many := Nat.le_add_left w.readers.length (moves w.readers).length
      clear ha
      change a ∈ (Reset.sequence fieldBias h w.hn D.windows).inner at inner
      revert inner
      generalize D.windows = vs
      induction vs generalizing a with
      | nil => intro e; contradiction
      | cons v vs ih =>
        intro e
        rcases List.mem_append.mp e with e | e
        · exact v.bounded fieldBias h w.hn w.twice_pos many _ e sign
        · obtain ⟨a,hit,rfl⟩ := List.mem_map.mp e
          exact ih a hit
  obtain ⟨_,hit,eq⟩ := WindowPower.short _ _ (carrier (h+1) w.readers) t _
    hn pos (normalize_gap hn _) ((D.tape h).valid (2*k) (Nat.mul_pos (by decide) w.hk))
    ((D.tape h).last _ _) z
  have run := congrFun (Reset.tensor fieldBias h w.hn D.windows (carrier h w.readers) t) (X i)
  refine Eq.trans ?_ ((eq (inject w h t (X i)) y).trans (congrArg (fun v => v z * y) run))
  apply congrArg List.sum
  apply List.map_congr_left
  intro a ha
  have read := Table.read_eq (D.tape h).steps (D.tests h) _ (carrier_nd (h+1) w.readers)
    N c (inject w h t ∘ X) hr bounded i a.depth a.slot
      ((hit a ha).imp_right ((WindowPower.cacheSlots_iff (D.tape h).steps _ _ _ _ _ _ _).mpr))
  exact congrArg (fun x => x * (a.coeff * y)) read

end ThinMatmul.ReaderPolicy.DyadicBlock.Budget.Block

namespace ThinMatmul.ReaderPolicy.DyadicBlock.Budget.Block
open Lean.Grind Std Layer GradedMoments WeightedScan
attribute [local instance] Semiring.natCast
universe u v
variable {K : Type u} [CommRing K] {A : Type v} [Field A] [LE A] [DecidableLE A] [LT A]
    [LawfulOrderLT A] [IsLinearOrder A] [OrderedRing A] {N d b k t φ q : Nat}
    {w : Budget K N d b k} (D : w.Block A)

theorem generated (E : Exponential A) (localExp : LocalBounds E)
    (params : WideList.Parameters N φ q t d) (hk : k ≤ N) :
    ∃ c : w.Packets A t, ∀ (h B : Nat), q ≤ B →
      let m := (w.ports h).size
      D.cost h c B ≤ B*m^t*N^265 ∧
      ∀ X : Fin B → Index w h t → K,
        let data := D.fill h c X
        (data.length:A) ≤ ((N^15:Nat):A)*2*(m:A)^t*E.e (-(2*(t:A)*BlockVariance.gap A N (2*d))) ∧
        ∀ (i : Fin B) (z : Index w (h+1) t) (y : K),
          D.read h X data i z y = D.target h t (X i) z * y := by
  obtain ⟨c⟩ := w.packets A params.positive.2.1
  refine ⟨c,fun h B hb => ?_⟩
  obtain ⟨ht,hd,large,many⟩ := params.scan_conditions hb
  exact ⟨D.work h c E localExp ht hd hk large many,
    fun X => ⟨D.stored h c X E localExp hd hk,D.exact h c X⟩⟩

end ThinMatmul.ReaderPolicy.DyadicBlock.Budget.Block
