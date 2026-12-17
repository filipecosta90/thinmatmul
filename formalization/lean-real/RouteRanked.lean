import RouteBatch
namespace ThinMatmul.IntegralAlgebra.VectorBranch.Routed
open MultiTensor (Tensor Restriction delta)
open PackedHistory (Batch Rank Active)
open PackedRestriction (Siblings)
open PackedBranch PackedBranch.Parallel
noncomputable section
open Classical
variable {m P B l d s I Q V U W n a b c r : ℕ} {hm : 0 < m}
  {t : Batch} {j : Job} {R : Type}

variable {X : Type} {xs : List X} {Y : R → Type} {ys : ∀ i, List (Y i)}
  {F : ∀ i, Y i → X → K hm} {L : Type} {h : L → R}

theorem joint_read (all : ∀ i, i ∈ xs) (inj : Function.Injective h)
    (c : Small hm P B d (fun (y : Σ q, Y q) x => F y.1 y.2 x)) :
    Fan P B d False xs (fun i => ys (h i)) (fun i => F (h i)) := by
  apply Fan.all
  obtain ⟨c,le⟩ := c
  let j (y : Σ i, On (ys (h i))) : Σ i, Y i := ⟨h y.1,y.2.val⟩
  have ji : Function.Injective j := by
    rintro ⟨i,u⟩ ⟨k,v⟩ e
    obtain rfl : i = k := inj (congrArg Sigma.fst e)
    exact congrArg (Sigma.mk i) (Subtype.ext (eq_of_heq (Sigma.mk.inj e).2))
  refine ⟨(c.input j ji (F':=fun y x => F (h y.1) y.2.val x)
    (fun _ _ => rfl)).output (full all) (fun _ _ => rfl),?_⟩
  simpa only [Circuit.output,List.length_map,Circuit.input] using le

theorem joint_held (all : ∀ i, i ∈ xs) (c : ∀ i, Small hm P B d (F i)) :
    Fan P B d True xs ys F := by
  intro I h _ one
  have hi := one trivial
  by_cases pos : Nonempty I
  · obtain ⟨i⟩ := pos
    obtain ⟨c,le⟩ := c (h i)
    let j (y : Σ k, On (ys (h k))) : Y (h i) := (hi.elim y.1 i) ▸ y.2.val
    have at_i (x : On (ys (h i))) : j ⟨i,x⟩ = x.val := rfl
    have ji : Function.Injective j := by
      rintro ⟨k,u⟩ ⟨l,v⟩ e
      obtain rfl := hi.elim i k
      obtain rfl := hi.elim i l
      exact congrArg (Sigma.mk i) (Subtype.ext e)
    let v := c.input j ji (F':=fun y x => F (h y.1) y.2.val x)
      (by rintro ⟨k,u⟩ x; obtain rfl := hi.elim i k; rfl)
    refine ⟨v.output (full all) (fun _ _ => rfl),?_⟩
    simpa only [Circuit.output,List.length_map,v,Circuit.input] using le
  · let j (y : Σ k, On (ys (h k))) : On xs := False.elim (pos ⟨y.1⟩)
    refine ⟨(Circuit.route hm P B j (fun y => False.elim (pos ⟨y.1⟩))).eq ?_,Nat.zero_le _⟩
    exact fun y => False.elim (pos ⟨y.1⟩)

theorem family [DecidableEq R] (A : Active R t)
    {T : Fin t.s → Tensor (K hm)} {D : Fin t.s → Bool → Tensor (K hm)}
    (f : ∀ i, Parallel.Fork (T i) (D i)) (ok : ∀ i, Joint P B 1 (f i).step)
    (ax : ∀ x, x ∈ (product (K hm) t.s T).xs)
    (ay : ∀ y, y ∈ (product (K hm) t.s T).ys)
    (az : ∀ z, z ∈ (product (K hm) t.s T).zs) : Family P B t.s (ranked A f) := by
  have c := joint_batch f ok
  have inj : Function.Injective (Parallel.Split.bits A) := by
    intro x y e
    by_contra ne
    obtain ⟨i,a,b⟩ := Parallel.Split.mismatch A x y ne
    rw [e,b] at a
    contradiction
  refine ⟨joint_held (F:=fun i => (batch _ f (Parallel.Split.bits A i)).maps.left) ax
    (fun i => c.1 _),?_,?_⟩
  · exact joint_read (F:=fun q => (batch _ f q).maps.right)
      (ys:=fun q => (outcome D q).ys) ay inj c.2.1
  · exact joint_read (F:=fun q => (batch _ f q).maps.out)
      (ys:=fun q => (outcome D q).zs) az inj c.2.2

end
end ThinMatmul.IntegralAlgebra.VectorBranch.Routed
