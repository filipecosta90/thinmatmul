import BorderShape

/-! Numerical hypotheses only. Every allowed decrement, including one
which hits the current output, yields the polynomial degeneration. -/
set_option autoImplicit false
set_option maxHeartbeats 1300000
noncomputable section
namespace ThinMatmul.Border
universe u

def remaining (j k : Fin 3) : Fin 3 :=
  if j ≠ 0 ∧ k ≠ 0 then 0 else if j ≠ 1 ∧ k ≠ 1 then 1 else 2

theorem free {j k : Fin 3} (ne : j ≠ k) : remaining j k ≠ j ∧ remaining j k ≠ k := by
  revert j k
  decide

structure Series (s : ℕ) where
  sizes : ℕ → Box
  target : ℕ → Fin 3
  stride : ℕ → ℕ
  p : ℕ → ℕ
  output : List Bool → Fin 3
  chance : List Bool → ℝ
  valid : ∀ w, 0 ≤ chance w ∧ chance w ≤ 1
  pos : ∀ d ≤ s, ∀ i, 0 < sizes d i
  drop : ∀ d < s, ∀ i,
    sizes d i = sizes (d+1) i + if i = target d then stride d else 0
  width : ∀ d < s, 2 ≤ p d
  div : ∀ d < s, (p d+1)*stride d + 1 = sizes d 0 + sizes d 1 + sizes d 2
  next : ∀ w : List Bool, w.length < s → ∀ b : Bool,
    output (w++[b]) = if b then target w.length else output w

namespace Series
variable {s : ℕ} (S : Series s) (K : Type u) [Field K]

def leg (w : List Bool) := remaining (S.target w.length) (S.output w)
def swap (w : List Bool) := decide (S.target w.length = S.leg w+2)

def tree : Tree := fun w =>
  if S.target w.length = S.output w then ⟨S.leg w,1,zero_le_one,le_rfl⟩
  else ⟨S.leg w,S.chance w,(S.valid w).1,(S.valid w).2⟩

theorem leg_eq (w : List Bool) : (S.tree w).held = S.leg w := by
  unfold tree
  split <;> rfl

def move (w : List Bool) (h : w.length < s) (ne : S.target w.length ≠ S.output w) : Move where
  a := S.sizes w.length (S.leg w) - 1
  b := S.sizes (w.length+1) (S.target w.length)
  c := S.sizes w.length (S.output w)
  r := S.stride w.length
  p := S.p w.length - 1
  sw := S.swap w
  size := by
    have p := S.width _ h
    have hi := S.pos _ h.le (S.leg w)
    have hj := S.drop _ h (S.target w.length)
    simp only [ite_true] at hj
    have fit := S.div _ h
    rw [Nat.add_mul,one_mul] at fit
    rw [Nat.sub_add_cancel (by omega)]
    have all := total (free ne).1 (free ne).2 ne (S.sizes w.length)
    change S.sizes w.length (S.leg w) + _ + _ = _ at all
    omega

def policy : Policy K where
  tree := S.tree
  value w := physical K (S.sizes w.length) (S.output w)
  task w :=
    if h : w.length < s then
      if ne : S.target w.length ≠ S.output w then some (S.move w h ne) else none
    else none

theorem skip (w : List Bool) (h : w.length < s) (same : S.target w.length = S.output w) :
    (S.policy K).condition w := by
  have eq := S.next w h false
  simp only [Policy.condition,policy,dite_eq_left h,same,ne_eq,not_true_eq_false,
    tree,ite_true,List.length_append,List.length_cons,List.length_nil,eq,
    Bool.false_eq_true,ite_false]
  have changed (i) (ne : i ≠ S.output w) :
      S.sizes (w.length+1) i = S.sizes w.length i := by
    rw [S.drop _ h i,same,ite_eq_right ne,add_zero]
  rw [same_output K _ changed]
  simp only [dite_false,true_and]
  exact Deg.refl _

theorem split (w : List Bool) (h : w.length < s) (ne : S.target w.length ≠ S.output w) :
    (S.policy K).condition w := by
  have a : S.leg w ≠ S.target w.length := (free ne).1
  have b : S.leg w ≠ S.output w := (free ne).2
  have c := S.pos _ h.le (S.leg w)
  have pre : S.sizes w.length (S.leg w) = S.sizes w.length (S.leg w) - 1 + 1 :=
    (Nat.sub_add_cancel c).symm
  have post : S.sizes (w.length+1) (S.leg w) = S.sizes w.length (S.leg w) - 1 + 1 := by
    rw [Nat.sub_add_cancel c]
    exact (show S.sizes w.length (S.leg w) = _ by
      simpa [a] using S.drop _ h (S.leg w)).symm
  obtain ⟨j,k⟩ := other a b ne
  change inp (S.leg w) (S.swap w) = _ at j
  change out (S.leg w) (S.swap w) = _ at k
  simp only [Policy.condition,policy,dite_eq_left h,dite_eq_left ne,leg_eq]
  constructor
  · have raw : S.sizes w.length (inp (S.leg w) (S.swap w)) =
        S.sizes (w.length+1) (S.target w.length) + S.stride w.length := by
      rw [j,S.drop _ h (S.target w.length),ite_eq_left rfl]
    have pos : 0 < S.sizes (w.length+1) (S.target w.length) := S.pos _ (Nat.succ_le_of_lt h) (S.target w.length)
    have p := (oriented K _ _ pre raw (by omega)).1
    rw [k] at p
    exact p
  intro flag
  rw [S.next w h,List.length_append]
  cases flag
  · have r := (oriented K (S.leg w) (S.swap w) post (congrArg (S.sizes (w.length+1)) j)
      (S.pos _ (Nat.succ_le_of_lt h) _)).2
    rw [k] at r
    exact r
  · have j' : inp (S.leg w) (!S.swap w) = S.output w := by
      rw [← k];cases S.swap w <;> rfl
    have k' : out (S.leg w) (!S.swap w) = S.target w.length := by
      rw [← j];cases S.swap w <;> rfl
    have same : S.sizes (w.length+1) (inp (S.leg w) (!S.swap w)) =
        S.sizes w.length (S.output w) := by
      rw [j',S.drop _ h (S.output w),ite_eq_right ne.symm,add_zero]
    have r := (oriented K _ _ post same (S.pos _ h.le _)).2
    rw [k'] at r
    exact r

theorem legal : (S.policy K).Legal s := by
  intro w h
  by_cases e : S.target w.length = S.output w
  · exact S.skip K w h e
  · exact S.split K w h e

theorem interval (V H L : Box) (take : List Bool → Bool) :
    (∀ w ∈ (S.policy K).paths s, ∀ i,
      |(S.tree.count H w i:ℝ) - H i * S.tree.mass i w| ≤ s) ∧
    Deg (source (physical K (S.sizes 0) (S.output [])) V (volume (order H L)))
      (collect ((S.policy K).bundle s V H L take)) :=
  (S.policy K).interval s (S.legal K) V H L take
end Series
end ThinMatmul.Border
