import RouteFlow
import VectorBranchActual

namespace ThinMatmul.IntegralAlgebra.VectorBranch.Routed
open MultiTensor (Tensor Restriction delta)
open PackedHistory (Batch Rank Active)
open PackedRestriction (Siblings)
open PackedBranch PackedBranch.Parallel
noncomputable section
open Classical
variable {m P B l d s I Q V U W n a b c r : ℕ} {hm : 0 < m}
  {t : Batch} {j : Job} {R : Type}

/-- One dense layer per active root. It includes both alternative
children on a reader, but only one on a held leg. -/
def Joint (P B d : ℕ) {T : Tensor (K hm)} {D : R → Tensor (K hm)}
    (f : ∀ q, Restriction T (D q)) :=
  (∀ q, Small hm P B d (f q).maps.left) ∧
  Small hm P B d (fun (y : Σ q, (D q).Y) x => (f y.1).maps.right y.2 x) ∧
  Small hm P B d (fun (y : Σ q, (D q).Z) x => (f y.1).maps.out y.2 x)

theorem joint_empty {R : Type} [Subsingleton R] :
    Small hm P B 0 (fun (_ : Σ _ : R, Unit) (_ : Unit) => (1 : K hm)) := by
  refine ⟨(Circuit.route hm P B (fun _ : Σ _ : R, Unit => ()) ?_).eq ?_,le_rfl⟩
  · rintro ⟨i,⟨⟩⟩ ⟨j,⟨⟩⟩ _
    rw [Subsingleton.elim i j]
  · intro y x
    simp [delta]

def paired {X : Bool → Type} {Y : (Fin l → Bool) → Type}
    (x : Σ q : Fin (l+1) → Bool, X (q 0) × Y (fun i => q i.succ)) :
    (Σ u, X u) × (Σ q, Y q) := (⟨x.1 0,x.2.1⟩,⟨fun i => x.1 i.succ,x.2.2⟩)

theorem paired_inj {X : Bool → Type} {Y : (Fin l → Bool) → Type} :
    Function.Injective (paired (X:=X) (Y:=Y)) := by
  rintro ⟨p,x⟩ ⟨q,y⟩ e
  have h := Sigma.mk.inj (congrArg Prod.fst e)
  have k := Sigma.mk.inj (congrArg Prod.snd e)
  have val : p = q := funext (Fin.cases h.1 (fun i => congrFun k.1 i))
  subst q
  exact congrArg (Sigma.mk p) (Prod.ext (eq_of_heq h.2) (eq_of_heq k.2))

theorem joint_pair {X : Bool → Type} {Y : (Fin l → Bool) → Type} {U W : Type}
    {f : ∀ q, X q → U → K hm} {g : ∀ q, Y q → W → K hm}
    (a : Small hm P B 1 (fun (y : Σ q, X q) x => f y.1 y.2 x))
    (b : Small hm P B l (fun (y : Σ q, Y q) x => g y.1 y.2 x)) :
    Small hm P B (l+1)
      (fun (y : Σ q : Fin (l+1) → Bool, X (q 0) × Y (fun i => q i.succ)) (x : U × W) =>
        f (y.1 0) y.2.1 x.1 * g (fun i => y.1 i.succ) y.2.2 x.2) := by
  obtain ⟨a,ha⟩ := a
  obtain ⟨b,hb⟩ := b
  refine ⟨(a.pair b).input paired paired_inj (fun _ _ => rfl),?_⟩
  change (a.pair b).fs.length ≤ _
  rw [Circuit.pair_length]
  omega

theorem joint_batch {T : Fin l → Tensor (K hm)} {D : Fin l → Bool → Tensor (K hm)}
    (f : ∀ i, Parallel.Fork (T i) (D i)) (ok : ∀ i, Joint P B 1 (f i).step) :
    Joint P B l (batch l f) := by
  induction l with
  | zero =>
    refine ⟨fun q => ?_,joint_empty,joint_empty⟩
    exact ⟨(Circuit.route hm P B (id : Unit → Unit) Function.injective_id).eq
      (by intro x y; simp only [delta,id_eq,Subsingleton.elim x y,ite_true]; rfl),le_rfl⟩
  | succ l ih =>
    have b := ih (fun i => f i.succ) (fun _ => ok _)
    refine ⟨?_,joint_pair (l:=l) (X:=fun q => (D 0 q).Y)
          (Y:=fun q => (outcome (fun i : Fin l => D i.succ) q).Y)
          (f:=fun q => ((f 0).step q).maps.right)
          (g:=fun q => (batch l (fun i => f i.succ) q).maps.right) (ok 0).2.1 b.2.1,
      joint_pair (l:=l) (X:=fun q => (D 0 q).Z)
          (Y:=fun q => (outcome (fun i : Fin l => D i.succ) q).Z)
          (f:=fun q => ((f 0).step q).maps.out)
          (g:=fun q => (batch l (fun i => f i.succ) q).maps.out) (ok 0).2.2 b.2.2⟩
    intro q
    obtain ⟨a,ha⟩ := (ok 0).1 (q 0)
    obtain ⟨z,hz⟩ := b.1 (fun i => q i.succ)
    refine ⟨a.pair z,?_⟩
    change (a.pair z).fs.length ≤ _
    rw [Circuit.pair_length]
    omega

end
end ThinMatmul.IntegralAlgebra.VectorBranch.Routed
