import BorderDimension

/-! Dimension-weighted branch gains telescope on every valid history,
even when the held probabilities are changed arbitrarily. -/
set_option autoImplicit false
set_option maxHeartbeats 960000
noncomputable section
namespace ThinMatmul.Border
universe u
variable {K : Type u} {s : ℕ}

namespace Policy
variable (P : Policy K)

theorem prefix_tree (w v : List Bool) : (P.prefixAt w).tree v = P.tree (w++v) := by
  induction w generalizing P with
  | nil => rfl
  | cons b w ih => exact ih (P.child b)

theorem prefix_task (w v : List Bool) : (P.prefixAt w).task v = P.task (w++v) := by
  induction w generalizing P with
  | nil => rfl
  | cons b w ih => exact ih (P.child b)

theorem split_path (s : ℕ) (b : Bool) (w : List Bool) (h : b :: w ∈ P.paths (s+1)) :
    (P.task [] = none → b = false) ∧ w ∈ (P.child b).paths s := by
  cases b <;> cases e : P.task [] <;> simp [paths,e] at h ⊢ <;> exact h

def Cancels (s : ℕ) (D : List Bool → ℝ) :=
  ∀ w : List Bool, w.length < s → ∀ b : Bool, ((P.prefixAt w).task [] = none → b = false) →
    let Q := P.prefixAt w
    D (w++[b]) * Q.factor 1 b * Q.factor 2 b =
      D w * (Q.tree []).chance b 1 * (Q.tree []).chance b 2

theorem telescope (D : List Bool → ℝ) (law : P.Cancels s D) (w : List Bool) (h : w ∈ P.paths s) :
    D w * P.ideal 1 w * P.ideal 2 w = D [] * P.tree.mass 1 w * P.tree.mass 2 w := by
  induction s generalizing P D w with
  | zero =>
    simp [paths] at h
    simp [h,ideal,Tree.mass]
  | succ s ih =>
    cases w with
    | nil => have := P.lengths _ _ h; simp at this
    | cons b w =>
      obtain ⟨ok,tail⟩ := P.split_path _ _ _ h
      let C := P.child b
      have sub : C.Cancels s (fun v => D (b::v)) :=
        fun v hv => law (b::v) (by simpa)
      have endEq : D (b::w) * C.ideal 1 w * C.ideal 2 w =
          D [b] * C.tree.mass 1 w * C.tree.mass 2 w := ih C _ sub w tail
      have startEq : D [b] * P.factor 1 b * P.factor 2 b =
          D [] * (P.tree []).chance b 1 * (P.tree []).chance b 2 :=
        law [] (by simp) b ok
      rw [ideal,ideal,Tree.mass,Tree.mass]
      calc
        _ = D (b::w)*C.ideal 1 w*C.ideal 2 w * (P.factor 1 b*P.factor 2 b) := by
          unfold C; ring
        _ = D [b]*P.factor 1 b*P.factor 2 b * (C.tree.mass 1 w*C.tree.mass 2 w) := by
          rw [endEq]; ring
        _ = _ := by rw [startEq];rw [show C.tree=P.tree.child b by rfl];ring
end Policy

namespace Series
variable (S : Series s)
def growth := (S.policy ℚ).ideal
def prob (w : List Bool) := S.tree.mass 0 w * S.tree.mass 1 w * S.tree.mass 2 w

theorem factor_eq (w : List Bool) (h : w.length < s)
    (ne : S.target w.length ≠ S.output w) (b : Bool) (i : Fin 3) :
    ((S.policy ℚ).prefixAt w).factor i b =
      if i = S.leg w then ((if b then 1 else S.p w.length+1 : ℕ):ℝ) / S.p w.length
      else 1 := by
  have a : S.p w.length-1+1 = S.p w.length := Nat.sub_add_cancel (by have := S.width _ h;omega)
  have e : S.p w.length-1+2 = S.p w.length+1 := by omega
  unfold Policy.factor Policy.multiple Policy.width
  rw [Policy.prefix_task,Policy.prefix_tree,List.append_nil]
  simp only [policy,dite_eq_left h,dite_eq_left ne,leg_eq,move,e,a]
  by_cases hit : i = S.leg w
  · simp [hit,Nat.max_eq_left (by have := S.width _ h;omega : 1 ≤ S.p w.length)]
  simp [hit]

theorem reader (law : S.Prescribed) (w : List Bool) (h : w.length < s)
    (ne : S.target w.length ≠ S.output w) (read : S.leg w ≠ 0) (b : Bool) :
    (S.span (w++[b]):ℝ) *
      (((if b then 1 else S.p w.length+1 : ℕ):ℝ) / S.p w.length) =
      (S.span w:ℝ) * (S.tree w).chance b (S.leg w) := by
  have pos : 0 < S.p w.length := lt_of_lt_of_le (by decide) (S.width _ h)
  have sp := S.span_pos w h.le
  have num : (0:ℝ) < S.p w.length := by exact_mod_cast pos
  have tot : (0:ℝ) < S.span w := by exact_mod_cast sp
  have sum : ((S.p w.length:ℝ)+1) * S.span (w++[false]) + S.span (w++[true]) =
      S.p w.length * (S.span w:ℝ) := by exact_mod_cast S.partition_x w h ne read
  simp only [Node.chance,tree,ne,ite_false,ite_true,law w h ne read,ordinary]
  cases b <;> simp only [Bool.false_eq_true,ite_false,ite_true,Nat.cast_one,
    Nat.cast_add] <;> field_simp
  · linarith only [sum]

theorem native (law : S.Prescribed) :
    (S.policy ℚ).Cancels s (fun v => (S.span v:ℝ)) := by
  intro w h b ok
  dsimp only
  rw [Policy.prefix_tree,List.append_nil]
  by_cases ne : S.target w.length = S.output w
  · have hit : ((S.policy ℚ).prefixAt w).task [] = none := by
      rw [Policy.prefix_task,List.append_nil]
      simp [policy,h,ne]
    have b0 := ok hit
    subst b
    have one (i) : ((S.policy ℚ).prefixAt w).factor i false = 1 := by
      simp [Policy.factor,Policy.width,Policy.multiple,hit]
    have good (i) : (S.tree w).chance false i = 1 := by simp [tree,ne,Node.chance]
    change _ = (S.span w:ℝ) * (S.tree w).chance false 1 * (S.tree w).chance false 2
    simp [one,good,S.span_skip w h ne]
  rw [S.factor_eq w h ne b 1,S.factor_eq w h ne b 2]
  change _ = (S.span w:ℝ) * (S.tree w).chance b 1 * (S.tree w).chance b 2
  have miss (i) (e : i ≠ S.leg w) : (S.tree w).chance b i = 1 := by
    simp [Node.chance,leg_eq,e]
  rcases (show S.leg w = 0 ∨ S.leg w = 1 ∨ S.leg w = 2 by omega) with e|e|e
  · have diff : S.output w ≠ 0 := by
      have a : S.leg w ≠ S.output w := (free ne).2
      omega
    have other : S.target w.length ≠ 0 := by
      have a : S.leg w ≠ S.target w.length := (free ne).1
      omega
    have same : S.span (w++[b]) = S.span w := by
      rw [span,span,S.next w h,List.length_append]
      have out : (if b then S.target w.length else S.output w) ≠ 0 := by split <;> assumption
      simp [extent,out,diff,S.drop w.length h 0,Ne.symm other]
    rw [miss 1 (by omega),miss 2 (by omega),same]
    simp [e]
  · have a := S.reader law w h ne (by omega) b
    rw [e] at a
    rw [miss 2 (by omega)]
    simpa [e] using a
  · have a := S.reader law w h ne (by omega) b
    rw [e] at a
    rw [miss 1 (by omega)]
    simpa [e] using a

theorem cancellation (law : S.Prescribed) (w : List Bool)
    (h : w ∈ (S.policy ℚ).paths s) :
    (S.span w:ℝ) * S.growth 1 w * S.growth 2 w =
      (S.span []:ℝ) * S.tree.mass 1 w * S.tree.mass 2 w :=
  Policy.telescope _ _ (S.native law) w h
end Series
end ThinMatmul.Border
