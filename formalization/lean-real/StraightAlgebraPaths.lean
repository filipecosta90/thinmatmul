import StraightAlgebraProducts

/-! Generate the same ordered path list with one-factor labels in
place of the tower-valued product. Each term uses at most t labels per
layer and an optional final zero. -/
set_option autoImplicit false
set_option maxHeartbeats 650000
namespace ThinMatmul.BudgetTransfer.AlgebraDots
open IntegralAlgebra SmoothOrders GradedExpansion WindowPower Layer StoppedList
variable {m b P t r I x y k n : ℕ} {S J : Type} {K : Type} [Lean.Grind.CommRing K]

def factors (p : Plan K S 1 P) (j : ℕ) : (t : ℕ) → Tuple S t → Move P → List K
  | t+1, s, i::e => p.mul j s.1 [i] :: factors p j t s.2 e
  | _, _, _ => []

theorem factors_eq (p : Plan K S 1 P) (j t : ℕ) (s : Tuple S t) (e : Move P) :
    value (factors p j t s e) = weight p j t s e := by
  induction t generalizing e with
  | zero => cases e <;> rfl
  | succ t ih =>
    cases e with
    | nil => rfl
    | cons i e => exact congrArg (p.mul j s.1 [i] * ·) (ih s.2 e)

structure Path (K S : Type) where
  depth : ℕ
  slot : S
  labels : List K

def Path.term (w : Path K S) : Term K S := ⟨w.depth,w.slot,value w.labels⟩
def Path.push (l : List K) (w : Path K S) := {w with labels := l ++ w.labels}

theorem push_eq (l : List K) (w : Path K S) :
    (w.push l).term = extend (value l) w.term := by
  simp only [Path.term,Path.push,extend,append]

variable (p : Plan K S 1 P) (stop : ℕ → Tuple S t → Bool)

def walk : ℕ → Tuple S t → List (Path K (Tuple S t))
  | 0, s => [⟨0,s,[]⟩]
  | j+1, s => if stop (j+1) s then [⟨j+1,s,[]⟩] else
      ((plan p t stop).edges j s).flatMap fun e =>
        (walk j (previous p j t s e)).map (Path.push (factors p j t s e))

theorem walk_eq (j : ℕ) (s : Tuple S t) :
    (walk p stop j s).map Path.term = (plan p t stop).expand j s := by
  induction j generalizing s with
  | zero => rfl
  | succ j ih =>
    rw [walk,Plan.expand]
    by_cases h : stop (j+1) s
    · erw [ite_eq_left h,ite_eq_left h]; rfl
    erw [ite_eq_right h,ite_eq_right h]
    rw [List.map_flatMap]
    congr 1
    funext e
    rw [← ih]
    simp only [List.map_map,Function.comp_def,push_eq,factors_eq,plan]

variable (fs : List (Step (E m) S P))
    (small : ∀ f ∈ fs, EdgeBits m b f)

include small in
theorem factors_small (j t : ℕ) (s : Tuple S t) (e : Move P) :
    let l := factors (base fs) j t s e
    l.length ≤ t ∧ ∀ x ∈ l, Height (orders m) x (2^b) := by
  induction t generalizing e with
  | zero => cases e <;> simp [factors]
  | succ t ih =>
    cases e with
    | nil => simp [factors]
    | cons i e =>
      obtain ⟨len,h⟩ := ih s.2 e
      rw [factors]
      refine ⟨Nat.succ_le_succ len,?_⟩
      intro x hx
      rcases List.mem_cons.mp hx with rfl|hit
      · exact edge_bits fs small j _ _
      · exact h x hit

include small in
theorem walk_small (j : ℕ) (s : Tuple S t) (w : Path (E m) (Tuple S t))
    (hit : w ∈ walk (base fs) stop j s) :
    w.labels.length ≤ j*t ∧ ∀ x ∈ w.labels, Height (orders m) x (2^b) := by
  induction j generalizing s w with
  | zero =>
    rw [walk,List.mem_singleton] at hit
    subst w
    simp
  | succ j ih =>
    rw [walk] at hit
    split at hit
    · rw [List.mem_singleton] at hit
      subst w
      simp
    obtain ⟨e,_,he⟩ := List.mem_flatMap.mp hit
    obtain ⟨u,hu,rfl⟩ := List.mem_map.mp he
    obtain ⟨a,g⟩ := factors_small fs small j t s e
    obtain ⟨c,f⟩ := ih _ _ hu
    simp only [Path.push,List.length_append,List.mem_append,Nat.succ_mul]
    exact ⟨by omega, fun x h => Or.elim h (g x) (f x)⟩

end ThinMatmul.BudgetTransfer.AlgebraDots
