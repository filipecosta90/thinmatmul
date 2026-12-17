import ThinMatmul.OuterSubstitution

/-!
# Three returns in Appendix D

R i j w W P witnesses multiplication on sides i,j with at least
2^w columns and at most W operations and P products. The interface
allows arbitrary shared linear circuits. The quantities x and w use
the same log units and the target exponent is a/b. Powers with
negative exponents are expressed by clearing denominators.
-/
namespace ThinMatmul.ThreeSteps

structure Size where
  i : Nat
  j : Nat
  area : Nat
  x : Nat
  q : Nat
  φ : Nat

abbrev Realizes := Nat → Nat → Nat → Nat → Nat → Prop

variable {R : Realizes} {a b L n A : Nat} {u v w z : Size}

def Fits (s : Size) (φ loss W P : Nat) :=
  W ≤ s.area*2^φ ∧ P*2^loss ≤ s.area*(2^loss+2^φ)

def Step (R : Realizes) (a b L : Nat) (u v : Size)
    (φ loss out saving bonus : Nat) :=
  ∀ t W P, R v.i v.j t W P → Fits v φ loss W P →
  ∃ t' W' P', R u.i u.j t' W' P' ∧ Fits u out saving W' P' ∧
    a*u.x + b*t + b*bonus ≤ b*t' + a*v.x + b*L*u.q

theorem transfer {s : Size} {φ ψ p q W P : Nat}
    (h : Fits s φ p W P) (small : φ ≤ ψ) (enough : q ≤ p) : Fits s ψ q W P := by
  refine ⟨Nat.le_trans h.1 (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by decide) small)),?_⟩
  obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le enough
  apply Nat.le_of_mul_le_mul_right _ (Nat.pow_pos (by decide : 0 < 2) (n := k))
  rw [Nat.mul_assoc P,← Nat.pow_add,Nat.mul_assoc s.area,Nat.add_mul,← Nat.pow_add,← Nat.pow_add]
  exact Nat.le_trans h.2 (Nat.mul_le_mul_left _ (Nat.add_le_add_left
    (Nat.pow_le_pow_right (by decide : 0 < 2) (Nat.le_trans small (Nat.le_add_right _ _))) _))

theorem terminal {φ loss : Nat} (pos : 0 < φ) (floor : z.i*z.j ≤ z.area) :
    Fits z φ loss (2*(z.i*z.j)) (z.i*z.j) := by
  constructor
  · rw [Nat.mul_comm]
    exact Nat.mul_le_mul floor (Nat.pow_le_pow_right (by decide : 0 < 2) pos)
  · exact Nat.mul_le_mul floor (Nat.le_add_right _ _)

/-- Each child is cropped to the requested floor sizes as part of
the step. The only cost certificate left at the root is its own. -/
theorem three {p q r s t f g e h bonus : Nat}
    (first : Step R a b L u v u.φ p f s bonus)
    (second : Step R a b L v w v.φ q g t 0)
    (third : Step R a b L w z w.φ r e h 0)
    (base : R z.i z.j 0 (2*(z.i*z.j)) (z.i*z.j))
    (pos : 0 < w.φ) (floor : z.i*z.j ≤ z.area)
    (small : g ≤ u.φ) (small' : e ≤ v.φ) (fit : p ≤ t) (fit' : q ≤ h) :
    ∃ m W P, R u.i u.j m W P ∧ Fits u f s W P ∧
      a*u.x + b*bonus ≤ b*m + a*z.x + b*L*(u.q+v.q+w.q) := by
  obtain ⟨m₂,W₂,P₂,r₂,c₂,d₂⟩ := third _ _ _ base (terminal pos floor)
  obtain ⟨m₁,W₁,P₁,r₁,c₁,d₁⟩ := second _ _ _ r₂ (transfer c₂ small' fit')
  obtain ⟨m,W,P,r₀,c₀,d₀⟩ := first _ _ _ r₁ (transfer c₁ small fit)
  refine ⟨m,W,P,r₀,c₀,?_⟩
  rw [Nat.mul_add,Nat.mul_add]
  omega

theorem width {m bonus : Nat}
    (bound : a*u.x + b*bonus ≤ b*m + a*z.x + b*L*(u.q+v.q+w.q))
    (κ : a ≤ b) (last : n*z.x ≤ u.x) (dec : w.q ≤ v.q) (dec' : v.q ≤ u.q)
    (top : n*u.q ≤ u.x) (big : 1+3*L ≤ A) :
    n*(a*u.x+b*bonus) ≤ n*(b*m)+b*A*u.x := by
  have tail := Nat.mul_le_mul κ last
  have qs := Nat.mul_le_mul_left n (show u.q+v.q+w.q ≤ 3*u.q by omega)
  have sum : n*(u.q+v.q+w.q) ≤ 3*u.x := by
    rw [Nat.mul_left_comm n] at qs
    omega
  have loss := Nat.mul_le_mul_left (b*L) sum
  have total := Nat.mul_le_mul_right u.x (Nat.mul_le_mul_left b big)
  have step := Nat.mul_le_mul_left n bound
  grind

theorem wider {m : Nat} (lo : u.x ≤ 2*n*u.q)
    (standard : n*(a*u.x+b*(2*(A+2)*u.q)) ≤ n*(b*m)+b*A*u.x) :
    n*(a*u.x)+2*b*u.x ≤ n*(b*m) := by
  have := Nat.mul_le_mul_left (b*(A+2)) lo
  grind

open Lean.Grind

abbrev Rect (i j k : Nat) := Circuit (Fin i × Fin j) (Fin j × Fin k) (Fin i × Fin k)

def vector (i j : Nat) : Rect i j 1 where
  Wire := Fin i × Fin j
  gates := (Schedule.fin i).pair (Schedule.fin j)
  outputs := (Schedule.fin i).pair (Schedule.fin 1)
  left := Form.read
  right z := .read (z.2,0)
  decode y := Form.sum (List.finRange j) fun t => Form.read (y.1,t)

def Supports (R : Realizes) :=
  ∀ i j k m W P, ∀ c : Rect i j k, 2^m ≤ k → c.work ≤ W → c.products ≤ P →
    (∀ (K : Type) [CommRing K] (x : Fin i × Fin j → K) (y : Fin j × Fin k → K)
      (o : Fin i × Fin k), c.eval x y o =
        ((List.finRange j).map (fun t => x (o.1,t) * y (t,o.2))).sum) →
    R i j m W P

theorem base_case (ok : Supports R) (i j : Nat) :
    R i j 0 (2*(i*j)) (i*j) := by
  have prod : (vector i j).products = i*j := by simp [Circuit.products,vector]
  refine ok i j 1 0 _ _ (vector i j) (by decide) ?_ (Nat.le_of_eq prod) ?_
  · have left := (vector i j).gates.total_le
      (fun z => ((vector i j).left z).cost + ((vector i j).right z).cost)
      (k := 0) (fun _ => Nat.le_refl _)
    have right := (vector i j).outputs.total_le (fun o => ((vector i j).decode o).cost)
      (k := j) (fun o => by
        have e := Form.cost_sum_le (List.finRange j) (fun t => Form.read (o.1,t))
          (m := 0) (fun _ => Nat.le_refl _)
        rw [List.length_finRange,Nat.zero_add,Nat.mul_one] at e
        exact e)
    rw [Nat.mul_zero] at left
    rw [show (vector i j).outputs.size = i by simp [vector]] at right
    rw [Circuit.work,prod]
    omega
  · intro K _ x y o
    have h : o.2 = 0 := Fin.ext (by omega)
    rw [Circuit.eval,vector]
    dsimp only
    rw [Form.eval_sum,h]
    rfl

theorem compose {p q r s t f g e h bonus : Nat}
    (ok : Supports R)
    (first : Step R a b L u v u.φ p f s bonus)
    (second : Step R a b L v w v.φ q g t 0)
    (third : Step R a b L w z w.φ r e h 0)
    (pos : 0 < w.φ) (floor : z.i*z.j ≤ z.area)
    (small : g ≤ u.φ) (small' : e ≤ v.φ) (fit : p ≤ t) (fit' : q ≤ h)
    (κ : a ≤ b) (last : n*z.x ≤ u.x) (dec : w.q ≤ v.q) (dec' : v.q ≤ u.q)
    (top : n*u.q ≤ u.x) (big : 1+3*L ≤ A) :
    ∃ m W P, R u.i u.j m W P ∧ W ≤ u.area*2^f ∧ P*2^s ≤ u.area*(2^s+2^f) ∧
      n*(a*u.x+b*bonus) ≤ n*(b*m)+b*A*u.x ∧
      (u.x ≤ 2*n*u.q → bonus = 2*(A+2)*u.q → n*(a*u.x)+2*b*u.x ≤ n*(b*m)) := by
  obtain ⟨m,W,P,c,⟨work,prod⟩,loss⟩ := three first second third (base_case ok _ _)
    pos floor small small' fit fit'
  have gain := width loss κ last dec dec' top big
  exact ⟨m,W,P,c,work,prod,gain,fun lo eq => wider (A := A) lo (eq ▸ gain)⟩

end ThinMatmul.ThreeSteps
