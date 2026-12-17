import TiltExplore
import TiltPlace
import PowerTotal

/-! All three nested enumerations are charged, including the
rejected calls. Each bound holds before inspecting the result. -/
set_option autoImplicit false
set_option maxHeartbeats 1400000
set_option maxRecDepth 7000
namespace ThinMatmul.Cascade.Compile.Guarded.First
open BudgetTransfer ShortListScale Real Filter
variable {A C D ρ δ x y z H S E w : ℝ} {M n u v L m d r t a b K : ℕ}

open IntegerScale (child)
variable {N : ℕ}

abbrev Three (n u v t : ℕ) :=
  Flat.Aspect n t × Flat.Aspect u t × Flat.Aspect v t

def grids (n u v t : ℕ) : List (Three n u v t) :=
  cross (Flat.aspectList n t) (cross (Flat.aspectList u t) (Flat.aspectList v t) Prod.mk) Prod.mk

abbrev Charge (t L : ℕ) :=
  ∀ {n u v : ℕ}, Stations n u v t L → (M : ℕ) → M^2 ≤ n →
    Three n u v t → ℕ → ℕ → List Entry → ℕ

def each (fee : Charge t L) (g : Stations n u v t L) (a b M : ℕ) (hm : M^2 ≤ n) :=
  ((grids n u v t).map fun s => ((trials [n,u,v] (a*b)).map (fee g M hm s a b)).sum).sum

def tilts (fee : Charge t L) (g : Stations n u v t L) (a b : ℕ) :=
  ((List.range (n+1)).map fun M =>
    if hm : M^2 ≤ n then each fee g a b M hm else 1).sum

def total (fee : Charge t L) (g : Engine t L) (a b : ℕ) :=
  ((List.range ((a*b).log2+1)).map fun n =>
    if h : g.start ≤ n then tilts fee (g.ready n h) a b else 1).sum

def Controlled (fee : Charge t L) (B : ℕ → ℕ) :=
  ∀ {n u v} (g : Stations n u v t L) (M : ℕ) (hm : M^2 ≤ n)
    (s : Three n u v t) (a b : ℕ), 0 < a → 0 < b →
    ∀ xs ∈ trials [n,u,v] (a*b), fee g M hm s a b xs ≤ B (a*b)

variable {fee : Charge t L} {B : ℕ → ℕ}

def loops (N : ℕ) := (N+1)*((N+1)*(N+1)) * (8*N+1)^15

theorem each_le (h : Controlled fee B) (g : Stations n u v t L)
    (ha : 0<a) (hb : 0<b) (hn : n ≤ a*b) (hu : u ≤ a*b) (hv : v ≤ a*b) (hm : M^2 ≤ n) :
    each fee g a b M hm ≤ loops (a*b) * B (a*b) := by
  have count : (grids n u v t).length ≤ (a*b+1)*((a*b+1)*(a*b+1)) := by
    rw [grids,length_cross,length_cross]
    exact Nat.mul_le_mul ((Flat.aspect_num ..).trans (Nat.add_le_add_right hn _))
      (Nat.mul_le_mul ((Flat.aspect_num ..).trans (Nat.add_le_add_right hu _))
        ((Flat.aspect_num ..).trans (Nat.add_le_add_right hv _)))
  unfold each loops
  rw [mul_assoc _ ((8*(a*b)+1)^15)]
  refine le_trans ?_ (Nat.mul_le_mul_right _ count)
  apply sum_bounded
  intro s _
  exact (sum_bounded _ _ (h g _ hm s a b ha hb)).trans
    (Nat.mul_le_mul_right _ (trials_three n u v a b))

def bill (B : ℕ → ℕ) (N : ℕ) :=
  (N+1)*(1+(N+1)*(1+loops N*B N))

theorem bill_poly (p : Poly B) : Poly (bill B) := by
  have a := Poly.linear.add (Poly.constant 1)
  have c : Poly loops := (a.mul (a.mul a)).mul
    ((((Poly.constant 8).mul Poly.linear).add (Poly.constant 1)).power 15)
  exact a.mul ((Poly.constant 1).add (a.mul ((Poly.constant 1).add (c.mul p))))

theorem total_le (h : Controlled fee B) (g : Engine t L) (ha : 0<a) (hb : 0<b) :
    total fee g a b ≤ bill B (a*b) := by
  have le := Nat.log2_le_self (a*b)
  have len {n : ℕ} (h : n ≤ a*b) : (List.range (n+1)).length ≤ a*b+1 := by
    rw [List.length_range]
    omega
  unfold total bill
  refine le_trans ?_ (Nat.mul_le_mul_right _ (len le))
  apply sum_bounded
  intro n hn
  split
  · next ok =>
    have small := (Nat.le_of_lt_succ (List.mem_range.mp hn)).trans le
    refine le_trans ?_ (Nat.le_add_left ..)
    unfold tilts
    refine le_trans ?_ (Nat.mul_le_mul_right _ (len small))
    apply sum_bounded
    intro M _
    split
    · next hm =>
      have one : child n ≤ a*b := (Nat.findGreatest_le _).trans small
      have two : child (child n) ≤ a*b := (Nat.findGreatest_le _).trans one
      exact (each_le h _ ha hb small one two hm).trans (Nat.le_add_left ..)
    · exact Nat.le_add_right ..
  · exact Nat.le_add_right ..

end ThinMatmul.Cascade.Compile.Guarded.First
