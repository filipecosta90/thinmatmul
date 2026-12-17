import ThinMatmul.LayerSequence
import ThinMatmul.LayerStages

/-!
# Compiling sequences to the finite construction

For n ≥ 256 and B ≤ n, a bound on the number of instructions and
their largest digit count already controls both depth and the number
of stored-slot tests. The remaining size checks concern only the
original dimensions, the local coordinate counts and padded space.
-/
namespace ThinMatmul.Layer.Sequence
open Lean.Grind Std ThinMatmul.Copies ThinMatmul.Construction
variable {n g R B d b k r a P : Nat}

theorem power_room (hn : 256 ≤ n) : n^12 ≤ 2^n := by
  obtain ⟨m,rfl⟩ := Nat.exists_eq_add_of_le hn
  clear hn
  induction m with
  | zero => decide
  | succ m ih =>
    let n := 256+m
    change (n+1)^12 ≤ 2^(n+1)
    change n^12 ≤ 2^n at ih
    have step := GradedExpansion.Plan.ratio (n := 12) (P := 1) (x := n)
      (by omega) (by omega) 1
    rw [Nat.pow_succ 2 n]
    simp only [Nat.mul_one,Nat.pow_one] at step
    rw [Nat.mul_comm (2^n)]
    exact Nat.le_trans step (Nat.mul_le_mul_left _ ih)

theorem room {l : Nat} (hn : 256 ≤ n) (hg : 0 < g) (small : B ≤ n)
    (mesh : R ≤ n) (layers : 10*l ≤ g*n*R) :
    (6*(B*n^8)+14)*l ≤ 2^(g*n) := by
  let x := g*n
  have hx : n ≤ x := Nat.le_mul_of_pos_left _ hg
  have size : B*n^8 ≤ x^9 := by
    rw [show x^9 = x*x^8 by grind]
    exact Nat.mul_le_mul (Nat.le_trans small hx) (Nat.pow_le_pow_left hx _)
  have up : l ≤ x^2 := by
    rw [Nat.pow_two]
    exact Nat.le_trans (show l ≤ g*n*R by omega)
      (Nat.mul_le_mul_left _ (Nat.le_trans mesh hx))
  have bound : 6*(B*n^8)+14 ≤ x^10 := by
    rw [Nat.pow_succ x 9]
    have big : 1 ≤ x^9 := Nat.pow_pos (by omega)
    exact Nat.le_trans (show 6*(B*n^8)+14 ≤ x^9*20 by omega)
      (Nat.mul_le_mul_left _ (by omega))
  have z := Nat.mul_le_mul bound up
  rw [← Nat.pow_add] at z
  exact Nat.le_trans z (power_room (by omega : 256 ≤ x))

universe u v
variable {K : Type u} [CommRing K] {A : Type v} [CommRing A] [LE A]
  {E U S : Type} [CommRing E] [CommRing U]

structure Budget (l : List (Action E S P)) (n g R B d b : Nat) : Prop where
  count : 10*l.length ≤ g*n*R
  fan : P ≤ 2^(g*n)
  width : ∀ z ∈ l, z.width ≤ B*n^8
  space : ∀ z ∈ l, z.slots ≤ d*(b*b)*2^(g*n^2*R)

variable (bias : Bias A) (l : List (Action E S P))

theorem fits (hn : 256 ≤ n) (hg : 0 < g) (hB : 0 < B) (small : B ≤ n)
    (hr : 0 < R) (mesh : R ≤ n) (budget : Budget l n g R B d b) :
    Fits (program bias l) n g R B d b := by
  have dep := depth bias l _ budget.width
  have len := length bias l
  have both : (Program.steps (program bias l)).length + (program bias l).length ≤ 2^(g*n) := by
    apply Nat.le_trans _ (room hn hg small mesh budget.count)
    rw [show 6*(B*n^8)+14 = (6*(B*n^8)+4)+10 by omega,Nat.add_mul]
    exact Nat.add_le_add dep len
  have power : g*n ≤ g*n^2*R := Nat.le_trans (Nat.mul_le_mul_left _
    (by rw [Nat.pow_two]; exact Nat.le_mul_of_pos_right _ (by omega))) (Nat.le_mul_of_pos_right _ hr)
  have size := bounds bias l budget.width budget.space
  have pos : 1 ≤ B*n^8 := Nat.mul_pos hB (Nat.pow_pos (by omega))
  exact ⟨Nat.le_trans len budget.count,budget.fan,by omega,
    Nat.le_trans both (Nat.pow_le_pow_right (by decide) power),
    fun z hz => Nat.le_trans (size z hz).1 (Nat.max_le.mpr ⟨pos,Nat.le_refl _⟩),
    fun z hz => (size z hz).2⟩

variable [DecidableEq S] [DecidableLE A] [LT A] [LawfulOrderLT A]
  [IsLinearOrder A] [OrderedRing A]

/-- Only the unexpanded tensor identity and the local shape bounds
are required. In particular, the caller supplies no expansion plan,
track proof, centered bit laws or cut tests. -/
def construct (D : Coordinates U E a) (hom : Hom U K) (m : Ports E S d b k r)
    (ok : m.Correct (apply l)) (sizes : Sizes n g R a d b k r)
    (hn : 256 ≤ n) (hg : 0 < g) (hB : 0 < B) (small : B ≤ n)
    (hr : 0 < R) (mesh : R ≤ n) (budget : Budget l n g R B d b) :
    Stages K A n g R B :=
  stages D hom m (program bias l) ok (correct bias l) sizes
    (fits bias l hn hg hB small hr mesh budget)

end ThinMatmul.Layer.Sequence
