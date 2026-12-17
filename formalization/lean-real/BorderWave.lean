import BorderEvolution
/-! Explicit reached keys for a full group. The passive tensor may
be the unused second root. The inputs here are numerical bounds on
the schedules, dot sizes, path probabilities and threshold. -/
set_option autoImplicit false
set_option maxHeartbeats 1400000
noncomputable section
namespace ThinMatmul.Border
universe u
variable {K : Type u} [Field K] {I : Type} {s F H B t : ℕ} {τ δ A m : ℝ}

structure Wave (s : ℕ) (I : Type) where
  S : I → Series s
  keep : I → List Bool → Bool
  dest : Box
  equal : ∀ i, (S i).sizes s = dest

namespace Wave
open Grid
variable (w : Wave s I) (L : Law I)

def value (F H : ℕ) (i : I) (b : List Bool) :=
  (w.S i).deliver (L.U.dots i) (repeated H) (Grid.span F H) b

def packet (F H B : ℕ) : Group s I (Key F B) where
  series := w.S
  H _ := repeated H
  L _ := Grid.span F H
  keep := w.keep
  key z := label F B ((w.S z.1).output z.2) (w.value L F H z.1 z.2)

def unit (F B : ℕ) (c : ℝ) (j : Key F B) :=
  Group.unitCost c (extent w.dest j.1) (lengths j)

def next (F H B : ℕ) (τ c : ℝ) :=
  L.step (w.packet L F H B) τ lengths (w.unit F B c)

def first (R : Tensor K) (i : I) :=
  (physical K ((w.S i).sizes 0) ((w.S i).output [])).prod R

def last (R : Tensor K) (j : Key F B) :=
  (physical K w.dest j.1).prod R

structure Fits (F H B : ℕ) (c : ℝ) : Prop where
  scale : 4 ≤ F
  height : F ≤ H
  passive : 0 ≤ c
  room : ∀ i ∈ L.U.keys, Grid.room F H (L.U.count i)
  ordinary : ∀ i ∈ L.U.keys, (w.S i).Prescribed
  price : ∀ i ∈ L.U.keys,
    L.p i = Group.unitCost c ((w.S i).span []) (L.U.dots i)
  good : ∀ i ∈ L.U.keys, ∀ b ∈ (w.S i).selected (w.keep i),
    (∃ u, (w.S i).Guard (L.U.dots i) b F H u) ∧
    ∀ k, Real.logb 2 (w.value L F H i b k) ≤ B

variable {w L} {c : ℝ}
namespace Fits
variable (h : w.Fits L F H B c)
include h

theorem read_key (i : I) (hi : i ∈ L.U.keys) (b : List Bool)
    (hb : b ∈ (w.S i).selected (w.keep i)) :
    Grid.lengths ((w.packet L F H B).key (i,b)) =
      (fun k => Grid.rounded F (w.value L F H i b k)) := by
  obtain ⟨⟨u,guard⟩,cap⟩ := h.good i hi b hb
  funext k
  exact Grid.read (lt_of_lt_of_le (Nat.cast_pos.mp guard.scale_pos)
    (guard.delivery _ (Grid.span_pos h.scale h.height) k)) (cap k)

theorem sharp (τ : ℝ) :
    ((w.packet L F H B).threshold τ).Measured L.U (w.next L F H B τ c).U F
      L.p (w.unit F B c) := by
  refine ⟨h.scale, fun _ _ => rfl, ?_⟩
  rintro ⟨i,b⟩ e _
  obtain ⟨hi,hb⟩ := (((w.packet L F H B).threshold τ).edge L.U i b).mp e
  rw [Group.paths_eq] at hb
  have selected := (List.mem_filter.mp hb).1
  obtain ⟨u,guard⟩ := (h.good i hi b selected).1
  have len := ((w.S i).policy ℚ).lengths _ _ guard.valid
  refine ⟨H,u,c,h.passive,h.height,h.room i hi,rfl,rfl,h.ordinary i hi,guard,
    h.read_key i hi b selected,h.price i hi,?_⟩
  change Group.unitCost c (extent w.dest ((w.S i).output b)) _ =
    Group.unitCost c ((w.S i).span b) _
  rw [Series.span,len,w.equal]
  rfl

theorem ready (R : Tensor K) (τ : ℝ) :
    ((w.packet L F H B).threshold τ).Ready L.U (w.next L F H B τ c).U
      (w.first R) (fun _ => R) (w.last R) := by
  refine ⟨fun _ _ => Deg.refl _,?_,(h.sharp τ).legal_crop,fun _ _ => le_rfl⟩
  rintro ⟨i,b⟩ _ _
  change Deg ((physical K ((w.S i).sizes s) ((w.S i).output b)).prod R)
    ((physical K w.dest ((w.S i).output b)).prod R)
  rw [w.equal]
  exact Deg.refl _

theorem play (R : Tensor K) (τ : ℝ) :
    Deg (L.U.full (w.first R)) ((w.next L F H B τ c).U.full (w.last R)) :=
  ((w.packet L F H B).threshold τ).transfer L.U _ _ _ _ (h.ready R τ)

theorem step (prior : L.Sound F t A m τ δ) (low : 0 ≤ τ) (nn : 0 ≤ δ)
    (tail : ∀ i ∈ L.U.keys, 1 - (δ - (3*((F:ℝ)*B+1)^3)*τ) ≤
      totalWeight ((w.S i).selected (w.keep i)) (w.S i).prob) :
    (w.next L F H B τ c).Sound F (t+1) A m τ δ := by
  apply prior.advance _ _ _ (h.sharp τ) low nn
  intro i hi
  rw [Grid.card]
  push_cast
  exact tail i hi

omit h in
theorem finite (τ : ℝ) :
    (w.next L F H B τ c).U.keys.length ≤ 3*(F*B+1)^3 := by
  let V := (w.next L F H B τ c).U
  rw [← Grid.card]
  exact (List.toFinset_card_of_nodup V.distinct).symm.le.trans
    (Finset.card_le_univ _)

end Fits
end Wave
end ThinMatmul.Border
