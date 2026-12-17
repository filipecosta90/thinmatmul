import SectionThreeSupport
import SectionThreeSaved

/-! A saved row is a single tensor on the original entries, even at a
boundary inside the second triangular factor. -/
set_option autoImplicit false
set_option maxHeartbeats 600000
namespace ThinMatmul.SectionThree
open Polynomial Finset SharedScan
noncomputable section
open scoped Classical
variable {K : Type} [Field K] {d m R H g q : ℕ} {ε : ℝ}

def Factors.matrix (A : Factors K R m H) (g : ℕ)
    (S : Fin m ↪o Fin R) (f : Bool) (j : ℕ) (i : Fin d) (x y : Fin m) :=
  if f then ∑ a, mask (A.L S) (boundary d g j) i x a * A.U S a y
  else mask (A.U S) (boundary d g j) i x y

theorem mask_degree (M : Fin m → Fin m → K[X]) (h : ∀ a b, (M a b).natDegree ≤ H)
    (T : Finset (Fin d)) (i : Fin d) (a b : Fin m) : (mask M T i a b).natDegree ≤ H := by
  by_cases hi : i ∈ T
  · simpa only [mask,hi,ite_true] using h a b
  · simp [mask,hi,unit]; split <;> simp

theorem Factors.matrix_degree (A : Factors K R m H) (g : ℕ)
    (S : Fin m ↪o Fin R) (f : Bool) (j : ℕ) (i : Fin d) (x y : Fin m) :
    (A.matrix g S f j i x y).natDegree ≤ H+H := by
  unfold matrix
  split
  · exact natDegree_sum_le_of_forall_le _ _ (fun a _ => natDegree_mul_le.trans
      (Nat.add_le_add (mask_degree _ (A.dl S) _ _ _ _) (A.du S _ _)))
  · exact (mask_degree _ (A.du S) _ _ _ _).trans (Nat.le_add_right ..)

theorem Factors.read_eq (A : Factors K R m H) (g : ℕ) (e : Label R d m)
    (x : Word d m → K[X]) :
    A.read g e x = evaluate (A.matrix g e.1 e.2.1 e.2.2.1) e.2.2.2 x := by
  rcases e with ⟨S,f,j,r⟩
  cases f
  · rfl
  · exact (tensor_product (mask (A.L S) (boundary d g j)) (fun _ => A.U S)
      (A.matrix g S true j) (fun _ _ _ => rfl) r x).symm

theorem Factors.entry (A : Factors K R m H) (g : ℕ) (S : Fin m ↪o Fin R)
    (r : Word d m) (x : Word d m → K[X]) : A.read g (S,false,0,r) x = x r := by
  have hb : boundary d g 0 = ∅ := by simp [boundary]
  simp [read,saved,sources,hb,empty_stage]

def tails (m d g : ℕ) := univ.filter (fun w : Word d m => far g w)
def rows (R m d g q : ℕ) : Finset (Label R d m) :=
  univ ×ˢ univ ×ˢ range (q+1) ×ˢ tails m d g

def tests (R m q : ℕ) := Fintype.card (Fin m ↪o Fin R) * (2*(q+1))

theorem num_rows (R m d g q : ℕ) :
    (rows R m d g q).card = tests R m q * (tails m d g).card := by
  simp [rows,tests,mul_assoc]

theorem Factors.access (A : Factors K R m H) (e : Label R d m)
    (ok : Allowed g q e.2) :
    (∀ x, A.read g e x = x e.2.2.2) ∨ e ∈ rows R m d g q := by
  rcases e with ⟨S,f,j,r⟩
  change Allowed g q (f,j,r) at ok
  rcases ok with ⟨h,⟨rfl,rfl⟩|high⟩
  · exact .inl (A.entry g S r)
  · exact .inr (by simp [rows,tails,h,high])

theorem tail_bound {t ρ : ℝ} (ht : 0 < t) (ge : ε*d ≤ (g:ℝ))
    (bound : ∀ σ : ℝ, |σ| = 1 →
      (selected (fun _ : Fin d => test (m:=m) ε t σ) (t*ε/2) : ℝ) ≤ (m:ℝ)^d*ρ^d) :
    ((tails m d g).card:ℝ) ≤ 2*((m:ℝ)^d*ρ^d) := by
  let T := fun σ : ℝ => univ.filter (fun w : Word d m => ε*d ≤ σ*grade w)
  have single (σ : ℝ) (hs : |σ| = 1) : ((T σ).card:ℝ) ≤ (m:ℝ)^d*ρ^d := by
    have eq : (T σ).card = selected (fun _ : Fin d => test (m:=m) ε t σ) (t*ε/2) := by
      unfold selected
      rw [Fintype.card_subtype]
      congr 1
      ext w
      simp only [T,mem_filter,mem_univ,true_and,test_iff w σ ht]
    rw [eq]
    exact bound _ hs
  have sub : tails m d g ⊆ T 1 ∪ T (-1) := by
    intro w hw
    have h := ge.trans (mem_filter.mp hw).2
    simp only [mem_union,T,mem_filter,mem_univ,true_and,one_mul,neg_one_mul]
    exact le_abs.mp h
  have cnt := (card_le_card sub).trans (card_union_le _ _)
  rw [two_mul]
  exact (Nat.cast_le.mpr cnt).trans (by
    rw [Nat.cast_add];exact add_le_add (single _ (by simp)) (single _ (by simp)))

end
end ThinMatmul.SectionThree
