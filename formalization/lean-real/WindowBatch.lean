import WindowLocal
set_option autoImplicit false
set_option cleanup.letToHave false
set_option maxHeartbeats 800000
namespace ThinMatmul.IntegralAlgebra.Recover
open MultiTensor (Tensor Restriction delta)
open PackedHistory (Batch Rank Active)
open PackedRestriction (Siblings)
open PackedBranch PackedBranch.Parallel
open VectorBranch
open VectorBranch.Routed (paired paired_inj)
attribute [local instance high] wired
variable {m P B l d s I Q V U W n a b c r : ℕ} {hm : 0 < m}
  {t : Batch} {j : Job} {R : Type}

def joint_empty {R : Type} [Subsingleton R] :
    Run P B 0 (fun (_ : Σ _ : R, Unit) (_ : Unit) => (1 : K hm)) := by
  refine ⟨⟨(fun _ : Σ _ : R, Unit => ()),?_,[],by simp [IntegralLayers.cleared],rfl,?_⟩,le_rfl⟩
  · rintro ⟨i,⟨⟩⟩ ⟨j,⟨⟩⟩ _
    rw [Subsingleton.elim i j]
  · intro y x
    change @delta Unit (K hm) _ (fun a b => Classical.propDecidable (a=b)) () x = (1 : K hm)
    rw [Subsingleton.elim x ()]
    simp only [delta,ite_true]

def joint_pair {X : Bool → Type} {Y : (Fin l → Bool) → Type} {U W : Type}
    {f : ∀ q, X q → U → K hm} {g : ∀ q, Y q → W → K hm}
    (a : Run P B 1 (fun (y : Σ q, X q) x => f y.1 y.2 x))
    (b : Run P B l (fun (y : Σ q, Y q) x => g y.1 y.2 x)) :
    Run P B (l+1)
      (fun (y : Σ q : Fin (l+1) → Bool, X (q 0) × Y (fun i => q i.succ)) (x : U × W) =>
        f (y.1 0) y.2.1 x.1 * g (fun i => y.1 i.succ) y.2.2 x.2) := by
  obtain ⟨a,ha⟩ := a
  obtain ⟨b,hb⟩ := b
  refine ⟨(a.pair b).input paired paired_inj (fun _ _ => rfl),?_⟩
  change (a.pair b).fs.length ≤ _
  rw [VectorBranch.Circuit.pair_length]
  omega

def joint_batch {T : Fin l → Tensor (K hm)} {D : Fin l → Bool → Tensor (K hm)}
    (f : ∀ i, Parallel.Fork (T i) (D i)) (ok : ∀ i, Together P B 1 (f i).step) :
    Together P B l (batch l f) := by
  induction l with
  | zero =>
    refine ⟨fun q => ?_,joint_empty,joint_empty⟩
    refine ⟨⟨id, Function.injective_id,[],by simp [IntegralLayers.cleared],rfl,?_⟩,le_rfl⟩
    rintro ⟨⟩ ⟨⟩
    change @delta Unit (K hm) _ (fun a b => Classical.propDecidable (a=b)) () () = (1 : K hm)
    simp only [delta,ite_true]
  | succ l ih =>
    have b := ih (fun i => f i.succ) (fun _ => ok _)
    refine ⟨?_,joint_pair (l:=l) (X:=fun q => (D 0 q).Y)
          (Y:=fun q => (outcome (fun i : Fin l => D i.succ) q).Y)
          (f:=fun q => ((f 0).step q).maps.right)
          (g:=fun q => (batch l (fun i => f i.succ) q).maps.right) (ok 0).y b.y,
      joint_pair (l:=l) (X:=fun q => (D 0 q).Z)
          (Y:=fun q => (outcome (fun i : Fin l => D i.succ) q).Z)
          (f:=fun q => ((f 0).step q).maps.out)
          (g:=fun q => (batch l (fun i => f i.succ) q).maps.out) (ok 0).z b.z⟩
    intro q
    obtain ⟨a,ha⟩ := (ok 0).x (q 0)
    obtain ⟨z,hz⟩ := b.x (fun i => q i.succ)
    refine ⟨a.pair z,?_⟩
    change (a.pair z).fs.length ≤ _
    rw [VectorBranch.Circuit.pair_length]
    omega

end ThinMatmul.IntegralAlgebra.Recover
