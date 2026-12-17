import BorderInterval

/-! The three numerical lengths and the location of the output suffice.
They determine a polynomial multiplication tensor over every field. -/
set_option autoImplicit false
set_option maxHeartbeats 780000
noncomputable section
namespace ThinMatmul.Border
universe u
variable {K : Type u} [Field K]

def inp (i : Fin 3) (s : Bool) := if s then i+2 else i+1
def out (i : Fin 3) (s : Bool) := if s then i+1 else i+2

def physical (K : Type u) [Field K] (v : Box) (o : Fin 3) :=
  face (o+1) (plain K (v (o+1)-1) (v (o+2)))

theorem compat (K : Type u) [Field K] (a b : ℕ) (hb : 0 < b) :
    Deg (plain K (b-1) (a+1)).cycle (plain K a b).mirror ∧
    Deg (plain K a b).mirror (plain K (b-1) (a+1)).cycle := by
  have es : b-1+1 = b := Nat.sub_add_cancel hb
  have et : a+1+(b-1) = b+a := by omega
  constructor
  · refine Deg.select id (Fin.cast et.symm) (Fin.cast es.symm) ?_
    intro x y z
    change (if x.val + z.val = y.val then (1:K) else 0) = _
    simp [Tensor.mirror,add_comm]
  · refine Deg.select id (Fin.cast et) (Fin.cast es) ?_
    intro x y z
    change (if z.val + x.val = y.val then (1:K) else 0) = _
    simp [Tensor.cycle,add_comm]

theorem oriented (K : Type u) [Field K] {v : Box} (i : Fin 3) (s : Bool)
    {a b : ℕ} (ha : v i = a+1) (hb : v (inp i s) = b) (pos : 0 < b) :
    Deg (physical K v (out i s)) (face i (turn s (plain K a b))) ∧
    Deg (face i (turn s (plain K a b))) (physical K v (out i s)) := by
  unfold physical
  cases s
  · have e : out i false + 1 = i := by
      rcases (show i = 0 ∨ i = 1 ∨ i = 2 by omega) with rfl|rfl|rfl <;> rfl
    have f : out i false + 2 = inp i false := by
      rcases (show i = 0 ∨ i = 1 ∨ i = 2 by omega) with rfl|rfl|rfl <;> rfl
    rw [e,f,ha,hb,Nat.add_sub_cancel]
    exact ⟨Deg.refl _,Deg.refl _⟩
  · have e : out i true + 1 = inp i true := by
      rcases (show i = 0 ∨ i = 1 ∨ i = 2 by omega) with rfl|rfl|rfl <;> rfl
    have f : out i true + 2 = i := by
      rcases (show i = 0 ∨ i = 1 ∨ i = 2 by omega) with rfl|rfl|rfl <;> rfl
    rw [e,f,ha,hb]
    obtain ⟨x,y⟩ := compat K a b pos
    rcases (show i = 0 ∨ i = 1 ∨ i = 2 by omega) with rfl|rfl|rfl
    · exact ⟨x,y⟩
    · exact ⟨x.cycle.cycle,y.cycle.cycle⟩
    · exact ⟨x.cycle,y.cycle⟩

theorem physical_rank (K : Type u) [Field K] (v : Box) (o : Fin 3) :
    Ranked (v (o+2) + (v (o+1)-1)) (physical K v o) := by
  have h := plain_rank K (v (o+1)-1) (v (o+2))
  unfold physical face
  split
  · exact h
  split
  · exact h.cycle.cycle
  · exact h.cycle

theorem axis_distinct (i : Fin 3) (s : Bool) :
    i ≠ inp i s ∧ i ≠ out i s ∧ inp i s ≠ out i s := by
  rcases (show i = 0 ∨ i = 1 ∨ i = 2 by omega) with rfl|rfl|rfl <;> cases s <;> decide

theorem other {i j k : Fin 3} (ij : i ≠ j) (ik : i ≠ k) (jk : j ≠ k) :
    inp i (decide (j = i+2)) = j ∧ out i (decide (j = i+2)) = k := by
  revert i j k
  decide

theorem total {i j k : Fin 3} (ij : i ≠ j) (ik : i ≠ k) (jk : j ≠ k) (v : Box) :
    v i+v j+v k = v 0+v 1+v 2 := by
  rcases (show i = 0 ∨ i = 1 ∨ i = 2 by omega) with rfl|rfl|rfl <;>
    rcases (show j = 0 ∨ j = 1 ∨ j = 2 by omega) with rfl|rfl|rfl <;>
    rcases (show k = 0 ∨ k = 1 ∨ k = 2 by omega) with rfl|rfl|rfl <;> omega

theorem same_output (K : Type u) [Field K] {v w : Box} (o : Fin 3)
    (agree : ∀ j, j ≠ o → w j = v j) : physical K w o = physical K v o := by
  have a : o+1 ≠ o := by
    rcases (show o = 0 ∨ o = 1 ∨ o = 2 by omega) with rfl|rfl|rfl <;> decide
  have b : o+2 ≠ o := by
    rcases (show o = 0 ∨ o = 1 ∨ o = 2 by omega) with rfl|rfl|rfl <;> decide
  rw [physical,agree _ a,agree _ b]
  rfl
end ThinMatmul.Border
