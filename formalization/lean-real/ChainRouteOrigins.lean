import ChainRouteResidue

/-! Given the true returned monomials, compute the unique initial
residue on each root by inverting the exchange reversals. -/
namespace ThinMatmul
open Lean.Grind BlockVariance BlockVariance.Reader ReaderPolicy
open ReaderPolicy.DyadicBlock ReaderResidue
open PackedHistory (History)
universe u

theorem BlockVariance.Reader.Cursor.list_location {K : Type u} [CommRing K] {N : Nat}
    {l : List (Reader K N)} {a : Reader K N} (i : Cursor a l) :
    ∃ h : i.index < l.length, l[i.index]'h = a := by
  induction i with
  | here => exact ⟨Nat.succ_pos _,rfl⟩
  | later b i ih =>
    obtain ⟨h,eq⟩ := ih
    exact ⟨Nat.succ_lt_succ h,eq⟩

namespace RunClock.Config
variable {s b : Nat} {c : Counts} (a : Config)
    (K : Type u) [CommRing K] (b₀ r : Nat) (hn : 4 ≤ a.n) (hr : 2^b ≤ a.n)
    (w : State s c) (held : Held) (short : r ≤ Population.ell a.n)
    (v : History (a.batches (itinerary b b₀ r) c))
    (M : Fin s → Fin (2^b₀))

noncomputable def origin (j : Fin s) :=
  let P := PackedLink.natural (a.policy (itinerary b b₀ r) w)
  let e := twists (stride b b₀) (choice 0 P v j.val) (ticks b (bandList b₀ r))
  e.undo (label (stride_pos _ _) (M j).val)

noncomputable abbrev starts :=
  entries b₀ r hn hr short (List.ofFn (a.origin b₀ r w v M))

theorem starts_size : (a.starts b₀ r hn hr w short v M).length = s := by
  simp [starts,entries]

theorem starts_entry :
    ∀ p ∈ a.starts b₀ r hn hr w short v M, Entry b b₀ r p :=
  entries_ok b₀ r hn hr short _

theorem starts_large :
    ∀ p ∈ a.starts b₀ r hn hr w short v M, a.n^92 ≤ least p := by
  intro p h
  obtain ⟨_,_,rfl⟩ := List.mem_map.mp h
  exact Nat.le_min.mpr ⟨Nat.le_refl _,Nat.le_refl _⟩

noncomputable abbrev landing :=
  a.routed K b₀ r hn hr (a.starts b₀ r hn hr w short v M) w held

noncomputable abbrev ports :=
  a.readers K b₀ r hn hr (a.starts b₀ r hn hr w short v M)

theorem ports_size : (a.ports K b₀ r hn hr w short v M).length = s :=
  (Dual.make_size _ _ _ _ _ _).trans (a.starts_size b₀ r hn hr w short v M)

variable {x : Reader K a.n} (i : Cursor x (a.ports K b₀ r hn hr w short v M))

noncomputable def number : Fin s := ⟨i.index,by
  have h := i.list_location.choose
  rw [a.ports_size K b₀ r hn hr w short v M] at h
  exact h⟩

theorem starts_exact (q : Word (a.ports K b₀ r hn hr w short v M)) :
    x.shape (i.label q) = entryShape b₀ r hn hr short
      (a.origin b₀ r w v M (a.number K b₀ r hn hr w short v M i)) (a.n^92) (a.n^92)
        (Nat.le_refl _) (Nat.le_refl _) := by
  obtain ⟨h,eq⟩ := i.list_location
  simp only [ports,readers,Dual.make,starts,entries,List.getElem_map,List.getElem_ofFn] at eq
  have flat (p : Shape a.n) (y : Reader K a.n)
      (e : Dual.reader K b (bandList b₀ r) (by omega) hr p = y) (j : y.D.Labels) :
      y.shape j = p := by subst y; rfl
  exact flat _ x eq _

end RunClock.Config
end ThinMatmul
