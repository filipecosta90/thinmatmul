import ThinMatmul.PackedRestrictionPoints
import ThinMatmul.PackedRestrictionSlots

/-! Evaluation and transposed interpolation for the three sets of
columns. The order of the three factors on a leg depends on which
columns it holds and which of the other two roles it plays. -/
namespace ThinMatmul.PackedRestriction
open Lean.Grind MultiTensor
open PackedDigit (cross cross_nodup cross_length)
open ScanCircuit (sumOn)
open Classical
noncomputable section
universe u
variable {K : Type u} [Field K] {A L P : Dimensions} {d : Nat}

abbrev Points (K : Type u) (P : Dimensions) := ∀ a, Samples K (P a)
abbrev Wire (P : Dimensions) (d : Nat) := Eval (P 0) d × Eval (P 1) d × Eval (P 2) d

def wires (P : Dimensions) (d : Nat) :=
  cross (points (P 0) d) (cross (points (P 1) d) (points (P 2) d))

theorem wires_nd (P : Dimensions) (d : Nat) : (wires P d).Nodup :=
  cross_nodup (points_nd _ _) (cross_nodup (points_nd _ _) (points_nd _ _))

def wireCount (P : Dimensions) (d : Nat) :=
  let size := fun a => ((List.range d).map (P a)).prod
  size 0 * size 1 * size 2

theorem wire_count (P : Dimensions) (d : Nat) : (wires P d).length = wireCount P d := by
  simp only [wires,cross_length,points_length,wireCount,Nat.mul_assoc]

def atX (q : Points K P) (u : Slot) (t : Wire P d) :=
  evaluate (q 0) u.1 t.1 * evaluate (q 2) u.2.1 t.2.2 * interpolate (q 1) u.2.2 t.2.1

def atY (q : Points K P) (u : Slot) (t : Wire P d) :=
  evaluate (q 1) u.1 t.2.1 * evaluate (q 0) u.2.1 t.1 * interpolate (q 2) u.2.2 t.2.2

def atZ (q : Points K P) (u : Slot) (t : Wire P d) :=
  evaluate (q 2) u.1 t.2.2 * evaluate (q 1) u.2.1 t.2.1 * interpolate (q 0) u.2.2 t.1

def gridMaps (A L : Dimensions) (q : Points K P) (d : Nat) :
    Maps (diag K (wires P d)) (grid K d A L) := ⟨atX q,atY q,atZ q⟩

theorem split_forms (q : Points K P) (d : Nat) (s : PackedHistory.Triple Slot) :
    sumOn (wires P d) (fun t => atX q (s 0) t * atY q (s 1) t * atZ q (s 2) t) =
      three (fun a => sumOn (points (P a) d)
        (contribution (q a) (first s a) (second s a) (third s a))) := by
  unfold three wires
  rw [Semiring.mul_assoc, ← separate, ← separate]
  apply congr_sum
  intro t _
  change atX q (s 0) t * atY q (s 1) t * atZ q (s 2) t =
    contribution (q 0) (s 0).1 (s 1).2.1 (s 2).2.2 t.1 *
      (contribution (q 1) (s 1).1 (s 2).2.1 (s 0).2.2 t.2.1 *
       contribution (q 2) (s 2).1 (s 0).2.1 (s 1).2.2 t.2.2)
  unfold atX atY atZ contribution
  grind

theorem grid_product (u : PackedHistory.Triple Slot) :
    three (fun a => if third u a = (fun i => first u a i + second u a i)
      then (1:K) else 0) = if Hit u then 1 else 0 := by
  let eq := fun a => third u a = (fun i => first u a i + second u a i)
  have hit : Hit u ↔ eq 0 ∧ eq 1 ∧ eq 2 := by
    constructor
    · intro h
      exact ⟨congrFun h 0,congrFun h 1,congrFun h 2⟩
    · rintro ⟨a,b,c⟩
      unfold Hit
      funext i
      have z : i = 0 ∨ i = 1 ∨ i = 2 := by omega
      rcases z with rfl|rfl|rfl
      · exact a
      · exact b
      · exact c
  change three (fun a => if eq a then (1:K) else 0) = _
  rw [three]
  by_cases a : eq 0 <;> by_cases b : eq 1 <;> by_cases c : eq 2 <;>
    simp [hit,a,b,c,Semiring.mul_one,Semiring.mul_zero]

theorem all_grid_forms (q : Points K P) (d : Nat)
    (distinct : ∀ a i, i < d → Function.Injective (q a i))
    (room : ∀ a i, i < d → plus A L a i ≤ P a i)
    (s : PackedHistory.Triple Slot) (hs : ∀ a, s a ∈ positions d A L a) :
    sumOn (wires P d) (fun t => atX q (s 0) t * atY q (s 1) t * atZ q (s 2) t) =
      (grid K d A L).coeff (s 0) (s 1) (s 2) := by
  rw [split_forms,grid_coeff, ← grid_product]
  apply congrArg three
  funext a
  have hx := (member (hs a)).1
  have hy := (member (member (hs (a+1))).2).1
  have hz := (member (member (hs (a+2))).2).2
  rw [plus12] at hy
  rw [plus21] at hz
  exact box_convolution (q a) (distinct a) (room a) hx hy hz

def gridRank (A L P : Dimensions) (q : Points K P) (d : Nat)
    (distinct : ∀ a i, i < d → Function.Injective (q a i))
    (room : ∀ a i, i < d → plus A L a i ≤ P a i) : Rank (grid K d A L) where
  Wire := Wire P d
  eq := inferInstance
  wires := wires P d
  distinct := wires_nd P d
  formula := ⟨gridMaps A L q d,by
    intro a ha b hb c hc
    refine (diag_form _ (wires_nd P d) (atX q a) (atY q b) (atZ q c)).trans ?_
    apply all_grid_forms q d distinct room (legs a b c)
    intro i
    have h : i = 0 ∨ i = 1 ∨ i = 2 := by omega
    rcases h with rfl|rfl|rfl
    · exact ha
    · exact hb
    · exact hc⟩

end
end ThinMatmul.PackedRestriction
