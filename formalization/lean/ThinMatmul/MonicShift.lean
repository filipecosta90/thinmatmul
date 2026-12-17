import ThinMatmul.PanelTiles
import ThinMatmul.SpareCopies

/-!
# The companion shift of a monic relation

A relation X^d = ∑ fᵢ Xⁱ acts on d coefficients by shifting and
replacing the top monomial. Multiplication by x is evaluation of x
at this shift. All such operators commute and send the constant
basis vector to x, giving associativity and commutativity.
-/

namespace ThinMatmul.Monic
open Lean.Grind ThinMatmul.Panel ThinMatmul.SpareCopies
universe u
variable {K : Type u} [CommRing K]

structure Rule (K : Type u) where
  degree : Nat
  pos : 0 < degree
  rhs : Fin degree → K

namespace Rule
variable (r : Rule K)
abbrev V := Fin r.degree → K

def first : Fin r.degree := ⟨0,r.pos⟩
def last : Fin r.degree := ⟨r.degree-1,by have := r.pos; omega⟩

def basis (i : Fin r.degree) : r.V := fun j => if i = j then 1 else 0

def constants (a : K) := scale a (r.basis r.first)

def shift (x : r.V) : r.V := fun i =>
  (if i.val = 0 then 0 else x ⟨i.val-1, by omega⟩) + x r.last * r.rhs i

theorem shift_linear : Linear r.shift := by
  constructor
  · intro x y; funext i
    simp only [shift,plus]
    split <;> grind
  · intro c x; funext i
    simp only [shift,scale]
    split <;> grind

theorem shift_basis (i : Nat) (h : i+1 < r.degree) :
    r.shift (r.basis ⟨i,by omega⟩) = r.basis ⟨i+1,h⟩ := by
  funext j
  simp only [shift,basis,last,Fin.ext_iff]
  grind

theorem shift_last : r.shift (r.basis r.last) = r.rhs := by
  funext j
  simp only [shift,basis,last,Fin.ext_iff]
  grind

def power : Nat → r.V → r.V
  | 0 => id
  | n+1 => r.shift ∘ power n

theorem power_linear (n : Nat) : Linear (r.power n) := by
  induction n with
  | zero => exact ⟨fun _ _ => rfl,fun _ _ => rfl⟩
  | succ n ih => exact r.shift_linear.comp ih

theorem power_first (i : Nat) (h : i < r.degree) :
    r.power i (r.basis r.first) = r.basis ⟨i,h⟩ := by
  induction i with
  | zero => rfl
  | succ i ih =>
    rw [power,Function.comp_apply,ih (by omega),r.shift_basis i h]

theorem power_degree : r.power r.degree (r.basis r.first) = r.rhs := by
  have e : r.degree = (r.degree-1)+1 := by have := r.pos; omega
  change (fun n => r.power n (r.basis r.first)) r.degree = _
  exact (congrArg (fun n => r.power n (r.basis r.first)) e).trans (by
    exact (congrArg r.shift (r.power_first _ r.last.isLt)).trans r.shift_last)

def act (x y : r.V) : r.V := fun j =>
  total (List.finRange r.degree) (fun i => x i * r.power i.val y j)

theorem act_constants (c : K) (y : r.V) : r.act (r.constants c) y = scale c y := by
  funext j
  refine Eq.trans ?_ ((total_delta _ (List.nodup_finRange _) r.first (c * y j)).trans
    (ite_eq_left (List.mem_finRange _)))
  apply total_congr
  intro i _
  by_cases h : r.first = i
  · subst i
    simp [constants,scale,basis,Semiring.mul_one,first,power]
  · simp [constants,scale,basis,h,Semiring.mul_zero,Semiring.zero_mul]

theorem act_basis (x : r.V) : r.act x (r.basis r.first) = x := by
  funext j
  refine Eq.trans ?_ ((total_delta _ (List.nodup_finRange _) j (x j)).trans
    (ite_eq_left (List.mem_finRange _)))
  apply total_congr
  intro i _
  rw [r.power_first _ i.isLt]
  by_cases h : j = i
  · subst i; simp [basis,Semiring.mul_one]
  · simp [basis,h,Ne.symm h,Semiring.mul_zero]

theorem act_linear (x : r.V) : Linear (r.act x) := by
  constructor
  · intro a b; funext i
    simp only [act,(power_linear ..).add,plus,Semiring.left_distrib,total_add]
  · intro c a; funext i
    simp only [act,(power_linear ..).mul,scale]
    rw [through_total _ _ (fun v => c*v) (Semiring.left_distrib _)]
    apply total_congr
    intro j _
    grind

theorem linear_sum {f : r.V → r.V} (hf : Linear f)
    (x : Fin r.degree → r.V) (l : List (Fin r.degree)) :
    f (fun j => total l (fun i => x i j)) = fun j => total l (fun i => f (x i) j) := by
  induction l with
  | nil => exact hf.zero
  | cons i l ih =>
    exact (hf.add (x i) (fun j => total l (fun k => x k j))).trans
      (congrArg (plus (f (x i))) ih)

theorem commute {f : r.V → r.V} (hf : Linear f)
    (hs : ∀ y, f (r.shift y) = r.shift (f y)) (x y : r.V) :
    f (r.act x y) = r.act x (f y) := by
  have move (n : Nat) : f (r.power n y) = r.power n (f y) := by
    induction n with
    | zero => rfl
    | succ n ih => rw [power,Function.comp_apply,Function.comp_apply,hs,ih]
  refine Eq.trans (r.linear_sum hf (fun i => scale (x i) (r.power i.val y)) _) ?_
  simp only [hf.mul,move]
  rfl

theorem act_commute (x y z : r.V) :
    r.act x (r.act y z) = r.act y (r.act x z) :=
  r.commute (r.act_linear x) (fun u => (r.commute r.shift_linear (fun _ => rfl) x u).symm) y z

theorem act_comm (x y : r.V) : r.act x y = r.act y x := by
  simpa only [act_basis] using r.act_commute x y (r.basis r.first)

theorem act_assoc (x y z : r.V) : r.act (r.act x y) z = r.act x (r.act y z) := by
  rw [act_comm,r.act_commute z x,r.act_comm z y]

end Rule
end ThinMatmul.Monic
