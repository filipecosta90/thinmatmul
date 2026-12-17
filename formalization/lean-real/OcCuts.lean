import OcFair

/-! Conditioning on the complete reset tape. A cut is made just
after a step with a reset. The initial run has its specified label,
and the remaining run labels are independent fair bits. -/
set_option autoImplicit false
noncomputable section
namespace ThinMatmul.Border.Occupancy

def safe (ts : List ℝ) := ∀ t ∈ ts, 0 < t ∧ 2*t ≤ 1
def valid (ts : List ℝ) := safe ts ∧ (ts.map duration).sum = 1 ∧
  (ts.map (1-·)).prod = 1/2

def cuts : List ℝ → (List Bool → ℝ) → ℝ
  | [],F => F []
  | t::ts,F => (1-t)*cuts ts (fun w => F (false::w)) + t*cuts ts (fun w => F (true::w))

variable {ts us : List ℝ} {w v : List Bool}

theorem cuts_const (ts : List ℝ) (a : ℝ) : cuts ts (fun _ => a) = a := by
  induction ts with
  | nil => rfl
  | cons t ts ih => rw [cuts,ih];ring

theorem cuts_add (ts : List ℝ) (F G : List Bool → ℝ) :
    cuts ts (fun w => F w + G w) = cuts ts F + cuts ts G := by
  induction ts generalizing F G with
  | nil => rfl
  | cons t ts ih =>
    simp only [cuts]
    rw [ih (fun w => F (false::w)) (fun w => G (false::w)),
      ih (fun w => F (true::w)) (fun w => G (true::w))]
    ring

theorem cuts_mul (ts : List ℝ) (a : ℝ) (F : List Bool → ℝ) :
    cuts ts (fun w => a * F w) = a * cuts ts F := by
  induction ts generalizing F with
  | nil => rfl
  | cons t ts ih =>
    simp only [cuts]
    rw [ih (fun w => F (false::w)),ih (fun w => F (true::w))]
    ring

theorem cuts_mono (ht : safe ts) {F G : List Bool → ℝ}
    (h : ∀ w, w.length=ts.length → F w ≤ G w) : cuts ts F ≤ cuts ts G := by
  induction ts generalizing F G with
  | nil => exact h [] rfl
  | cons t ts ih =>
    obtain ⟨p,q⟩ := ht t (by simp)
    have next : safe ts := fun x hx => ht x (by simp [hx])
    rw [cuts,cuts]
    exact add_le_add (mul_le_mul_of_nonneg_left (ih next (fun w l => h (false::w) (by simp [l])))
      (by linarith)) (mul_le_mul_of_nonneg_left (ih next (fun w l => h (true::w) (by simp [l]))) p.le)

theorem cuts_append (ts us : List ℝ) (F : List Bool → ℝ) :
    cuts (ts++us) F = cuts ts (fun w => cuts us (fun v => F (w++v))) := by
  induction ts generalizing F with
  | nil => rfl
  | cons t ts ih =>
    rw [List.cons_append,cuts,cuts,ih,ih]
    rfl

theorem cuts_any (ts : List ℝ) (F : Bool → ℝ) :
    cuts ts (fun w => F (w.any id)) =
      (ts.map (1-·)).prod * F false + (1-(ts.map (1-·)).prod)* F true := by
  induction ts with
  | nil => simp [cuts]
  | cons t ts ih =>
    rw [cuts]
    simp only [List.any_cons,id_eq,Bool.false_or,Bool.true_or,cuts_const,
      List.map_cons,List.prod_cons,ih]
    ring

theorem cuts_block (h : valid ts) (F : Bool → ℝ) :
    cuts ts (fun w => F (w.any id)) = (F false + F true)/2 := by
  rw [cuts_any,h.2.2]; ring

/-- Prepend the step durations to the current list of runs.
The first component keeps the leading duration separate. -/
def push : List ℝ → List Bool → (ℝ × List ℝ) → ℝ × List ℝ
  | [],_,z => z
  | _::_,[],z => z
  | t::ts,b::w,z =>
    let u := push ts w z
    if b then (duration t,u.1::u.2) else (duration t+u.1,u.2)

def lengths (ts : List ℝ) (w : List Bool) := push ts w (0,[])

theorem push_append (h : w.length=ts.length) (v : List Bool) (us : List ℝ) (z : ℝ × List ℝ) :
    push (ts++us) (w++v) z = push ts w (push us v z) := by
  induction ts generalizing w with
  | nil => simp_all [push]
  | cons t ts ih =>
    cases w with
    | nil => simp at h
    | cons b w => simp [push,ih (by simpa using h : w.length=ts.length)]

theorem lengths_append (h : w.length=ts.length) (v : List Bool) (us : List ℝ) :
    lengths (ts++us) (w++v) = push ts w (lengths us v) :=
  push_append h v us (0,[])

theorem lengths_sum (h : w.length=ts.length) :
    (lengths ts w).1 + (lengths ts w).2.sum = (ts.map duration).sum := by
  induction ts generalizing w with
  | nil => simp [lengths,push]
  | cons t ts ih =>
    cases w with
    | nil => simp at h
    | cons b w =>
      have q := ih (w:=w) (by simpa using h)
      unfold lengths at *
      cases b <;> simp [push,←q,add_assoc]

def toss (b : Bool) (F : ℝ → ℝ) (z : ℝ × List ℝ) :=
  fair z.2 (fun x => F ((if b then z.1 else 0) + x))

theorem occupy_eq (ts : List ℝ) (b : Bool) (F : ℝ → ℝ) :
    occupy ts b F = cuts ts (fun w => toss b F (lengths ts w)) := by
  induction ts generalizing b F with
  | nil => simp [occupy,cuts,lengths,push,toss,fair]
  | cons t ts ih =>
    rw [occupy,cuts]
    simp only [ih,lengths,push,Bool.false_eq_true,ite_false,ite_true,toss,fair]
    cases b <;>
      simp only [Bool.false_eq_true,ite_false,ite_true,zero_add,add_assoc,div_eq_mul_inv,
        mul_comm _ (2:ℝ)⁻¹,cuts_mul,cuts_add] <;> ring

end ThinMatmul.Border.Occupancy
end
