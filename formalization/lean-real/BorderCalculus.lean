import BorderLead
/-! Tensor degeneration over the original field. A map sends a target
coordinate to its vector of polynomial coefficients in the source.
Composition separates orders by a power substitution. -/
set_option autoImplicit false
set_option maxHeartbeats 900000
noncomputable section
namespace ThinMatmul.Border
open Polynomial
open scoped Classical
universe u
variable {K : Type u} [Field K]

structure Tensor (K : Type u) where
  L : Type
  M : Type
  R : Type
  [lf : Fintype L]
  [mf : Fintype M]
  [rf : Fintype R]
  val : L → M → R → K

attribute [instance] Tensor.lf Tensor.mf Tensor.rf

variable {I : Type} {A B D : Tensor K}

def pt (i : I) (j : I) : K[X] := if j = i then 1 else 0

def Tensor.form (A : Tensor K) (f : A.L → K[X]) (g : A.M → K[X]) (d : A.R → K[X]) :=
  ∑ i, ∑ j, ∑ k, C (A.val i j k) * (f i * g j * d k)

theorem Tensor.at_pt (A : Tensor K) (x : A.L) (y : A.M) (z : A.R) :
    A.form (pt x) (pt y) (pt z) = C (A.val x y z) := by
  simp [form,pt,mul_ite]

theorem Tensor.scale (A : Tensor K) (a b c : K[X])
    (f : A.L → K[X]) (g : A.M → K[X]) (d : A.R → K[X]) :
    A.form (fun x => a * f x) (fun y => b * g y) (fun z => c * d z) =
      a*b*c * A.form f g d := by
  unfold form
  simp_rw [Finset.mul_sum]
  exact Finset.sum_congr rfl (fun i _ => Finset.sum_congr rfl (fun j _ =>
    Finset.sum_congr rfl (fun k _ => by ring)))

theorem Tensor.delay (A : Tensor K) (q : ℕ)
    (f : A.L → K[X]) (g : A.M → K[X]) (d : A.R → K[X]) :
    A.form (fun x => Border.delay K q (f x)) (fun y => Border.delay K q (g y))
      (fun z => Border.delay K q (d z)) = Border.delay K q (A.form f g d) := by
  simp [form,map_sum]

theorem switch [Fintype I] (A : Tensor K) (p : I → K[X])
    (f : I → A.L → A.M → A.R → K[X]) :
    (∑ a, ∑ b, ∑ c, ∑ i, p i * f i a b c) =
      ∑ i, p i * ∑ a, ∑ b, ∑ c, f i a b c := by
  simp_rw [Finset.mul_sum]
  rw [Finset.sum_comm (f:=fun i a => ∑ b, ∑ c, p i * f i a b c)]
  apply Finset.sum_congr rfl
  intro a _
  rw [Finset.sum_comm (f:=fun i b => ∑ c, p i * f i a b c)]
  exact Finset.sum_congr rfl fun b _ => Finset.sum_comm

theorem Tensor.left [Fintype I] (A : Tensor K) (p : I → K[X])
    (f : I → A.L → K[X]) (g : A.M → K[X]) (d : A.R → K[X]) :
    A.form (fun x => ∑ i, p i * f i x) g d = ∑ i, p i * A.form (f i) g d := by
  rw [form]
  refine Eq.trans ?_ (switch A p (fun i a b c => C (A.val a b c)*(f i a * g b * d c)))
  simp_rw [Finset.sum_mul,Finset.mul_sum]
  exact Finset.sum_congr rfl (fun _ _ => Finset.sum_congr rfl (fun _ _ =>
    Finset.sum_congr rfl (fun _ _ => Finset.sum_congr rfl (fun _ _ => by ring))))

theorem Tensor.middle [Fintype I] (A : Tensor K) (p : I → K[X])
    (f : A.L → K[X]) (g : I → A.M → K[X]) (d : A.R → K[X]) :
    A.form f (fun y => ∑ i, p i * g i y) d = ∑ i, p i * A.form f (g i) d := by
  rw [form]
  refine Eq.trans ?_ (switch A p (fun i a b c => C (A.val a b c)*(f a * g i b * d c)))
  simp_rw [Finset.mul_sum,Finset.sum_mul,Finset.mul_sum]
  exact Finset.sum_congr rfl (fun _ _ => Finset.sum_congr rfl (fun _ _ =>
    Finset.sum_congr rfl (fun _ _ => Finset.sum_congr rfl (fun _ _ => by ring))))

theorem Tensor.right [Fintype I] (A : Tensor K) (p : I → K[X])
    (f : A.L → K[X]) (g : A.M → K[X]) (d : I → A.R → K[X]) :
    A.form f g (fun z => ∑ i, p i * d i z) = ∑ i, p i * A.form f g (d i) := by
  rw [form]
  refine Eq.trans ?_ (switch A p (fun i a b c => C (A.val a b c)*(f a * g b * d i c)))
  simp_rw [Finset.mul_sum]
  exact Finset.sum_congr rfl (fun _ _ => Finset.sum_congr rfl (fun _ _ =>
    Finset.sum_congr rfl (fun _ _ => Finset.sum_congr rfl (fun _ _ => by ring))))

structure Maps (A B : Tensor K) where
  x : B.L → A.L → K[X]
  y : B.M → A.M → K[X]
  z : B.R → A.R → K[X]

def Maps.valid (f : Maps A B) (r : ℕ) :=
  ∀ i j k, Lead r (A.form (f.x i) (f.y j) (f.z k)) (B.val i j k)

def Deg (A B : Tensor K) : Prop := ∃ f : Maps A B, ∃ r : ℕ, f.valid r

theorem Deg.select (x : B.L → A.L) (y : B.M → A.M) (z : B.R → A.R)
    (ok : ∀ i j k, A.val (x i) (y j) (z k) = B.val i j k) : Deg A B := by
  refine ⟨⟨fun i => pt (x i),fun j => pt (y j),fun k => pt (z k)⟩,0,?_⟩
  intro i j k
  dsimp
  rw [Tensor.at_pt,ok]
  exact Lead.exact _

theorem Deg.refl (A : Tensor K) : Deg A A := Deg.select id id id (fun _ _ _ => rfl)

def Maps.compose (f : Maps A B) (q : ℕ) (g : Maps B D) : Maps A D where
  x i a := ∑ x, g.x i x * delay K q (f.x x a)
  y j b := ∑ y, g.y j y * delay K q (f.y y b)
  z k c := ∑ z, g.z k z * delay K q (f.z z c)

theorem Maps.delay_valid (f : Maps A B) (g : Maps B D) {r s : ℕ}
    (hf : f.valid r) (hg : g.valid s) {q : ℕ} (big : s < q) :
    (f.compose q g).valid (q*r + s) := by
  intro i j k
  let u := g.x i
  let v := g.y j
  let w := g.z k
  let b x y z := X^(q*r)*C (B.val x y z)
  let a x y z := delay K q (A.form (f.x x) (f.y y) (f.z z))
  have summed : Agree (q*(r+1))
      (∑ x, u x * ∑ y, v y * ∑ z, w z * a x y z)
      (∑ x, u x * ∑ y, v y * ∑ z, w z * b x y z) := by
    exact Agree.sum _ _ (fun x => Agree.mul (Agree.sum _ _ fun y =>
      Agree.mul (Agree.sum _ _ fun z => Agree.mul ((hf x y z).delay q) _) _) _)
  have valid := (hg i j k).shift (q*r)
  unfold Lead
  apply Agree.trans _ valid
  dsimp only [compose]
  simp_rw [Tensor.left,Tensor.middle,Tensor.right,Tensor.delay]
  have h : q*r+s+1 ≤ q*(r+1) := by rw [Nat.mul_add,Nat.mul_one];omega
  apply Agree.trans (summed.lower h)
  apply Eq.mpr (congrArg (Agree _ _) ?_) (Agree.rfl _)
  unfold Tensor.form
  simp_rw [Finset.mul_sum]
  unfold b u v w
  exact Finset.sum_congr rfl (fun _ _ => Finset.sum_congr rfl (fun _ _ =>
    Finset.sum_congr rfl (fun _ _ => by ring)))

theorem Deg.trans (a : Deg A B) (b : Deg B D) : Deg A D := by
  obtain ⟨f,r,hf⟩ := a
  obtain ⟨g,s,hg⟩ := b
  exact ⟨f.compose (s+1) g,_,f.delay_valid g hf hg (Nat.lt_succ_self _)⟩
end ThinMatmul.Border
