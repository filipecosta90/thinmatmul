import RationalStopRead

/-! Reconstruct the whole stopped list from an integer decision book.
Only the finite boolean entries of its two matrices are inspected. -/
set_option autoImplicit false
namespace ThinMatmul.RationalStop.Integer
open WindowPower StoppedList
variable {S : Type} [DecidableEq S] {t : ℕ}

def Good (s : Schedule S) (t : ℕ) (T : List (Record S)) :=
  (∀ e ∈ rows s t T, e.2.length = t) ∧
    ∀ j (z : Tuple S t), check t T j z → (j,entries t z) ∈ rows s t T

theorem good (s : Schedule S) (t : ℕ) (γ : ℚ) (n : ℕ) (bs : List (Band S ℚ)) :
    Good s t (records s t γ n bs) := by
  rw [Good,stored,stops]
  exact ⟨cache_word bs s t γ n,fun j z h =>
    (cache_iff ([] : List (Layer.Step ℤ S 1)) bs s t γ n j z).mpr h⟩

def names {s : Schedule S} {T : List (Record S)} (h : Good s t T) : List (ℕ × Tuple S t) :=
  (rows s t T).attach.map fun x => (x.val.1,packTuple t x.val.2 (h.1 _ x.property))

theorem names_eq {s : Schedule S} {T : List (Record S)} (h : Good s t T) :
    (names h).map (fun x => (x.1,entries t x.2)) = rows s t T := by
  simp only [names,List.map_map,Function.comp_def,pack_entries]
  exact List.attach_map_subtype_val _

theorem listed {s : Schedule S} {T : List (Record S)} (h : Good s t T)
    (j : ℕ) (z : Tuple S t) (hj : check t T j z) : (j,z) ∈ names h := by
  have got := h.2 j z hj
  rw [← names_eq h] at got
  obtain ⟨⟨k,r⟩,mem,eq⟩ := List.mem_map.mp got
  have p := Prod.mk.inj eq
  exact (show (k,r) = (j,z) from Prod.ext p.1 (entries_inj _ _ _ p.2)) ▸ mem

universe u
variable {K : Type u} [Lean.Grind.CommRing K] {J : Type} {P I x y k r : ℕ}
  (a : Unpadded.Layout J S) (fs : List (Layer.Step K S P)) (ports : Ports J S K I x y k r t)

def materialize (T : List (Record S)) (h : Good a.slots t T) :
    Data K (Tuple S t) I x y k r t P where
  plan := plan fs t T
  slot := ports.slot
  entry z := (source a t z).bind ports.key
  dummy := ports.dummy
  cache := names h
  covers := listed h
  right := ports.right
  output := ports.output

theorem materialize_eq (γ : ℚ) (n : ℕ) (bs : List (Band S ℚ)) :
    materialize a fs ports _ (good a.slots t γ n bs) =
      data a fs (bs.map real) ports n (γ:ℝ) := by
  have cache : names (good a.slots t γ n bs) =
      cacheSlots (bs.map real) a.slots t (γ:ℝ) n := by
    have injective : Function.Injective (fun x : ℕ × Tuple S t => (x.1, entries t x.2)) :=
      fun a b h => Prod.ext (Prod.mk.inj h).1 (entries_inj _ _ _ (Prod.mk.inj h).2)
    apply List.map_injective_iff.mpr injective
    rw [names_eq,stored,cacheSlots_exact,lists]
  have p := checked_eq a.slots t γ n bs fs
  unfold materialize data
  congr

end ThinMatmul.RationalStop.Integer
