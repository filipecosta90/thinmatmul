import FiniteSlots

/-! Slot translation preserves the score distributions, all charged edges and the scalar bound. -/
set_option autoImplicit false
set_option maxHeartbeats 1400000
set_option maxRecDepth 5000

namespace ThinMatmul.BudgetTransfer.Flat
open SmoothOrders IntegralAlgebra IntegralLayers Layer WindowPower
variable {n m P s d C : ℕ} {S : Type}

def masks (e : S ≃ Fin s) (l : ℕ) (bs : List (Band S ℚ)) :=
  (bs.map (capture e l)).map Mask.band

theorem law (e : S ≃ Fin s) (l : ℕ) (b : Band S ℚ) (xs : List S)
    (h : GradeLaw n d C (RationalStop.real b) xs) :
    GradeLaw n d C (RationalStop.real (capture e l b).band) (xs.map e) := by
  induction h with
  | zero ys hy =>
    apply GradeLaw.zero
    intro i hi
    obtain ⟨j,hj,rfl⟩ := List.mem_map.mp hi
    simpa [Mask.band,capture,RationalStop.real] using hy j hj
  | array ys bits few small perm =>
    refine GradeLaw.array _ bits few small ?_
    simpa [Mask.band,capture,RationalStop.real,Function.comp_def] using perm
  | append _ _ ih jh => rw [List.map_append]; exact .append ih jh
  | perm _ p ih => exact .perm ih (p.map e)

theorem ticks (e : S ≃ Fin s) {l j : ℕ} (b : Band S ℚ) (hj : j < l) :
    (RationalStop.real (capture e l b).band).charge j = b.charge j := by
  simp [Mask.band,capture,RationalStop.real,hj]

theorem covered {K : Type} [Lean.Grind.CommRing K] (e : S ≃ Fin s) (fs : List (Step K S P))
    (bs : List (Band S ℚ)) (h : Covered fs (bs.map RationalStop.real)) :
    Covered (fs.map (changeSlots e)) ((masks e fs.length bs).map RationalStop.real) := by
  constructor
  · intro b hb j f hj active i
    simp only [masks,List.mem_map] at hb
    obtain ⟨_,⟨_,⟨c,hc,rfl⟩,rfl⟩,rfl⟩ := hb
    rw [List.getElem?_map,Option.map_eq_some_iff] at hj
    obtain ⟨g,hg,rfl⟩ := hj
    have len := List.getElem?_eq_some_iff.mp hg |>.choose
    have law := h.1 _ (List.mem_map_of_mem (f:=RationalStop.real) hc) j g hg active (e.symm i)
    constructor
    · simpa [Mask.band,capture,RationalStop.real,changeSlots,Row.map] using law.1
    intro a ha
    obtain ⟨x,hx,rfl⟩ := List.mem_map.mp ha
    rw [ticks _ _ len]
    simpa [Mask.band,capture,RationalStop.real] using! law.2 x hx
  · intro j hj
    rw [List.length_map] at hj
    obtain ⟨_,hb,act,chg⟩ := h.2 j hj
    obtain ⟨c,hc,rfl⟩ := List.mem_map.mp hb
    refine ⟨RationalStop.real (capture e fs.length c).band,?_,act,?_⟩
    · exact List.mem_map_of_mem (List.mem_map_of_mem (List.mem_map_of_mem hc))
    rw [ticks _ _ hj]
    exact chg

theorem heights {b : ℕ} (e : S ≃ Fin s) (fs : List (Step (E m) S P))
    (h : ∀ f ∈ fs, EdgeBits m b f) :
    ∀ g ∈ fs.map (changeSlots e), EdgeBits m b g := by
  intro g hg i x hx
  obtain ⟨f,hf,rfl⟩ := List.mem_map.mp hg
  rcases List.mem_cons.mp hx with rfl|hx
  · exact h f hf _ _ (List.mem_cons_self ..)
  obtain ⟨y,hy,rfl⟩ := List.mem_map.mp hx
  exact h f hf _ y (List.mem_cons_of_mem _ hy)

end ThinMatmul.BudgetTransfer.Flat
