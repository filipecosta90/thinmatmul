import WindowReader

/-! Deterministic data version of a simultaneous restriction. -/
set_option autoImplicit false
set_option cleanup.letToHave false
set_option maxHeartbeats 720000
namespace ThinMatmul.IntegralAlgebra.Recover
open PackedBranch PackedBranch.Parallel ReaderSwap
open MultiTensor (Restriction Tensor)
open VectorBranch VectorBranch.Routed
attribute [local instance high] wired
variable {m P B l : ℕ} {hm : 0 < m} {j : Job}

structure Run (P B d : ℕ) {X Y : Type} (F : Y → X → K hm) where
  data : VectorBranch.Circuit hm P B X Y F
  length : data.fs.length ≤ d

structure Together (P B d : ℕ) {R : Type} {T : Tensor (K hm)}
    {D : R → Tensor (K hm)} (f : ∀ q, Restriction T (D q)) where
  x : ∀ q, Run P B d (f q).maps.left
  y : Run P B d (fun (y : Σ q, (D q).Y) x => (f y.1).maps.right y.2 x)
  z : Run P B d (fun (y : Σ q, (D q).Z) x => (f y.1).maps.out y.2 x)

theorem Together.joint {R : Type} {T : Tensor (K hm)}
    {D : R → Tensor (K hm)} {f : ∀ q, Restriction T (D q)} (a : Together P B l f) :
    Routed.Joint P B l f :=
  ⟨fun q => ⟨(a.x q).data,(a.x q).length⟩,⟨a.y.data,a.y.length⟩,⟨a.z.data,a.z.length⟩⟩

theorem local_size (z : Method (K hm) j) (w n : ℕ) (L : Bool → ℕ)
    (size : (p z.second z.n+1)*L false + L true = p z.second z.n*n) :
    L false * cash z.second false z.n w + L true * cash z.second true z.n w ≤
      n * capacity z.second z.n w := by
  rw [← Fintype.card_fin (L false * _ + _),← Fintype.card_fin (n * _),
    ← Fintype.card_congr (after z w L),← Fintype.card_congr (before z w n)]
  exact new_card z.pos L size

def localRuns (z : Method (K hm) j) (w : ℕ) (fit : Fits P B z w) :
    Together P B 1 (z.split.routed z.pos w).step := by
  have size : p z.second z.n*j.r = j.b+j.c+j.a := by rw [z.count,j.size]
  refine ⟨fun q => ?_,?_,?_⟩
  · refine ⟨⟨id, Function.injective_id,[],by simp [IntegralLayers.cleared],rfl,?_⟩,Nat.zero_le _⟩
    intro i k
    apply Eq.trans _ (z.split.wired_left z.pos w q i k).symm
    exact @same_delta _ _ _ (fun a b => Classical.propDecidable (a=b)) _ i k
  · have ly := local_size z w (j.b+j.r) (lenY j) (by
      simp only [lenY,ite_true,Bool.false_eq_true,ite_false]
      rw [Nat.mul_add _ j.b,size]
      ring)
    have sy := (Nat.mul_le_mul_right _ (Nat.le_add_right _ j.a)).trans fit.2
    let c := serial (b:=B) (before z w (j.b+j.r)) (after z w (lenY j)) ly sy (right z w)
      (by intro y x;rw [right_eq];exact (fit.1 y.1).1 y.2 x)
    have h := funext fun y => funext (right_eq z w y)
    exact ⟨⟨c.entry,c.inj,c.fs,c.bits,c.scale,fun y x => (c.correct y x).trans (congrFun (congrFun h y) x)⟩,le_rfl⟩
  · have lz := local_size z w (j.b+j.r+j.a) (lenZ j) (by
      simp only [lenZ,ite_true,Bool.false_eq_true,ite_false]
      rw [Nat.mul_add _ (j.b+j.r) j.a,Nat.mul_add _ j.b j.r,size]
      ring)
    let c := serial (b:=B) (before z w (j.b+j.r+j.a)) (after z w (lenZ j)) lz fit.2 (out z w)
      (by intro y x;rw [out_eq];exact (fit.1 y.1).2 y.2 x)
    have h := funext fun y => funext (out_eq z w y)
    exact ⟨⟨c.entry,c.inj,c.fs,c.bits,c.scale,fun y x => (c.correct y x).trans (congrFun (congrFun h y) x)⟩,le_rfl⟩

end ThinMatmul.IntegralAlgebra.Recover
