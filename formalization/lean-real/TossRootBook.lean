import TossRoot

/-! Expose both the random list of targets and the coin word. The
marginal at any prefix is the original finite play for that prefix. -/
set_option autoImplicit false
set_option maxHeartbeats 750000
set_option maxRecDepth 6000
namespace ThinMatmul.Border.Tail.Toss.Root
open Real
open Occupancy (duration occupy)
open Gains (A B)
noncomputable section
variable {δ σ x t c C L : ℝ} {n k : ℕ} {ts : List ℝ} {a b : Jobs} {w : List Bool}

abbrev Prize := Jobs → List Bool → ℝ

def joint (σ : ℝ) (ts : List ℝ) (F : Prize) :=
  targets σ ts (fun a => run (1/2) (moves a) (F a))

def front (t : ℝ) (d : Draw) (F : Prize) : Prize :=
  fun a w => F (a++[(t,d.1)]) (d.2.1::d.2.2::w)

theorem joint_nil (σ : ℝ) (F : Prize) : joint σ [] F = F [] [] := rfl

theorem joint_cons (σ t : ℝ) (ts : List ℝ) (F : Prize) :
    joint σ (t::ts) F = toss σ t (fun d => joint σ ts (front t d F)) := by
  rw [joint,targets,toss]
  congr 1
  funext j
  let H : Bool → Bool → Jobs → ℝ := fun p q a =>
    run (1/2) (moves a) (front t (j,p,q) F a)
  have e (a : Jobs) : run (1/2) (moves (a++[(t,j)])) (F (a++[(t,j)])) =
      mix (A t (1/2)) (fun p => mix (B t (1/2)) (fun q => H p q a)) := by
    rw [moves_end]
    rfl
  simp only [e]
  rw [targets_mix σ ts _ (fun p a => mix (B t (1/2)) (fun q => H p q a))]
  congr 1
  funext p
  exact targets_mix σ ts _ (H p)

theorem joint_mono (h : ∀ t ∈ ts, Legal σ t) {F G : Prize}
    (cmp : ∀ a, a.map Prod.fst = ts.reverse → ∀ w, w.length = (moves a).length → F a w ≤ G a w) :
    joint σ ts F ≤ joint σ ts G := by
  induction ts generalizing F G with
  | nil => exact cmp [] rfl [] rfl
  | cons t ts ih =>
    rw [List.forall_mem_cons] at h
    rw [joint_cons,joint_cons]
    apply h.1.mono
    intro d
    apply ih h.2
    intro a ha w hw
    exact cmp _ (by simp [ha]) _ (by simp [moves_end,hw])

theorem joint_add (σ : ℝ) (ts : List ℝ) (F G : Prize) :
    joint σ ts (fun a w => F a w + G a w) = joint σ ts F + joint σ ts G := by
  induction ts generalizing F G with
  | nil => rfl
  | cons t ts ih =>
    rw [joint_cons,joint_cons,joint_cons,←toss_add]
    congr 1
    funext d
    exact ih (front t d F) (front t d G)

theorem joint_const (σ : ℝ) (ts : List ℝ) (v : ℝ) :
    joint σ ts (fun _ _ => v) = v := by
  induction ts with
  | nil => rfl
  | cons t ts ih =>
    rw [joint_cons]
    change toss σ t (fun _ => joint σ ts (fun _ _ => v)) = v
    rw [toss_const,ih]

def observe (a : Jobs) (b : Mark) (w : List Bool) : Data :=
  ⟨evaluate (moves a) b w (some false),evaluate (moves a) b w none,before a.reverse b w⟩

theorem observe_cons (a : Jobs) (b : Mark) (t : ℝ) (d : Draw) (w : List Bool) :
    observe (a++[(t,d.1)]) b (d.2.1::d.2.2::w) =
      (gain t b d).plus (observe a (after b d) w) := by
  simp only [observe,moves_end,evaluate,score,first,last,gain,after,mid,zero_add,add_div,
    List.reverse_append,List.reverse_singleton,List.singleton_append,before,Data.plus]

def slice (k : ℕ) (a : Jobs) := (a.reverse.take k).reverse

theorem slice_next (k : ℕ) (a : Jobs) (p : ℝ × Bool) :
    slice (k+1) (a++[p]) = slice k a ++ [p] := by simp [slice]

theorem joint_slice (σ : ℝ) (ts : List ℝ) (k : ℕ) (b : Mark) (F : Data → ℝ) :
    joint σ ts (fun a w => F (observe (slice k a) b w)) = play σ (ts.take k) b F := by
  induction ts generalizing k b F with
  | nil => simp [joint_nil,observe,evaluate,moves,slice,score,before,play]
  | cons t ts ih =>
    cases k with
    | zero =>
      simp only [slice,List.take_zero,List.reverse_nil,observe,evaluate,moves,score,before,
        zero_div,joint_const,play]
    | succ k =>
      rw [joint_cons,List.take_succ_cons,play]
      congr 1
      funext d
      refine Eq.trans ?_ (ih k (after b d) (fun p => F ((gain t b d).plus p)))
      congr 1
      funext a w
      simp only [front,slice_next,observe_cons]

theorem joint_occupation (h : ∀ t ∈ ts, Legal σ t) (f : ℝ → ℝ) :
    joint σ ts (fun a w => f (occupation a w)) = occupy ts false f := by
  have j := joint_slice σ ts ts.length none (fun p => f p.u)
  rw [List.take_length,occupied h] at j
  apply le_antisymm
  · rw [←show joint σ ts (fun a w => f ((observe (slice ts.length a) none w).u)) = occupy ts false f from j]
    apply joint_mono h
    intro a e w _
    have len : a.length=ts.length := by simpa using congrArg List.length e
    simp only [slice,←len,←List.length_reverse (as:=a),List.take_length,List.reverse_reverse]
    exact le_rfl
  · rw [←show joint σ ts (fun a w => f ((observe (slice ts.length a) none w).u)) = occupy ts false f from j]
    apply joint_mono h
    intro a e w _
    have len : a.length=ts.length := by simpa using congrArg List.length e
    simp only [slice,←len,←List.length_reverse (as:=a),List.take_length,List.reverse_reverse]
    exact le_rfl

end
end ThinMatmul.Border.Tail.Toss.Root
