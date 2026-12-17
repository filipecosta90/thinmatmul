import ThinMatmul.MultiRegularPlan
import ThinMatmul.PopulationSafety
import ThinMatmul.PopulationFunding

/-!
# The scheduled construction satisfies the local resource conditions

Combine the exact positive terminal dimensions and the common
initial coordinate bound with a regular history of the prescribed
length. All three storage bounds hold at every intermediate step.
-/
namespace ThinMatmul.MultiState
open Lean.Grind ThinMatmul.Population ThinMatmul.Dyadic
open ThinMatmul.Gains (Log)
universe u v
variable {K : Type u} [Field K] {n : Nat}
  {A : Type v} [Field A] [LE A] [LT A] [Std.IsLinearOrder A]
  [Std.LawfulOrderLT A] [OrderedRing A]

theorem start_shape (r x y z : Nat) :
    ∀ p ∈ both (pool (initial r) x y z),
      p.output = .x ∧ p.x = y+z+1 ∧ p.y ≤ y+z+1 ∧ p.z ≤ y+z+1 := by
  intro p h
  simp [pool,initial,both,mirror,List.mem_replicate] at h
  rcases h with ⟨_,rfl⟩ | ⟨_,rfl⟩ <;> simp [Shape.reflect,rootX] <;> omega

theorem prod_upper {s m : Nat} {f : Fin s → Nat} (h : ∀ i, f i ≤ m) :
    (List.ofFn f).prod ≤ m^s := by
  induction s with
  | zero => simp
  | succ s ih =>
    rw [List.ofFn_succ,List.prod_cons,Nat.pow_succ,Nat.mul_comm _ m]
    exact Nat.mul_le_mul (h 0) (ih (f := fun i => f i.succ) (fun _ => h _))

theorem start_bound {s : Nat} {f : Fin s → Shape} (e : s = 2*n^8)
    (h : ∀ i, (f i).x = 2^n ∧ (f i).y ≤ 2^n ∧ (f i).z ≤ 2^n) :
    ((start n).dims.atFactors f).Within (capacity n) := by
  have b (g : Shape → Nat) (hg : ∀ i, g (f i) ≤ 2^n) :
      (start n).copies * (start n).side * (start n).side *
        (List.ofFn (g ∘ f)).prod ≤ capacity n := by
    rw [capacity,← e]
    exact Nat.mul_le_mul_left _ (prod_upper hg)
  exact ⟨b Shape.x (fun i => Nat.le_of_eq (h i).1),
    b Shape.y (fun i => (h i).2.1), b Shape.z (fun i => (h i).2.2)⟩

theorem specialized_plan (L : Log A) (hn : 257 ≤ n) (pts : Available K n (20*ell n)) :
    Nonempty (SpecializedPlan K n) := by
  obtain ⟨X,Y,Z,_,hy,h⟩ := follow pts (start n) (n^8) (path (level n) n)
    (Nat.le_refl _) (x := 0) (y := 0) (z := 0) rfl rfl
  let l := both (pool (initial (n^8)) X Y Z)
  have eq : List.ofFn l.get = l := list_of_get l rfl
  obtain ⟨g,eg,run,reg,count⟩ := h [] l.get (by rw [eq,List.append_nil])
  rw [List.append_nil] at eg
  have pos (i : Fin l.length) : Positive (g i) := by
    apply pool_positive _ 0 0 0 _ (eg.mem_iff.mp _)
    exact List.mem_ofFn.mpr ⟨i,rfl⟩
  have funded := (estimates L (by omega) (parameter_limits hn) (funded_start L hn)).1
  have live : ((finishDots n).dims.atFactors g).Live :=
    ⟨funded.copies_pos,funded.side_pos,funded.width_pos,funded.side_pos,pos⟩
  have e : l.length = 2*n^8 := start_size ..
  have sz (i : Fin l.length) : (l.get i).need ≤ 2^n :=
    Nat.le_of_eq ((start_need _ X Y Z _ (List.get_mem l i)).trans hy)
  have shape (i : Fin l.length) :
      (l.get i).output = .x ∧ (l.get i).x = 2^n ∧
      (l.get i).y ≤ 2^n ∧ (l.get i).z ≤ 2^n := by
    rw [← hy]
    exact start_shape _ X Y Z _ (List.get_mem l i)
  have safe := run.safe_of_regular reg (by omega) (ell_small hn) live
    (start_bound (f := l.get) e (fun i => (shape i).2))
  obtain ⟨q,hq⟩ := pts.start
  refine ⟨⟨l.length,e,(start n).dims.atFactors l.get,(finishDots n).dims.atFactors g,
    ⟨rfl,rfl,rfl,rfl⟩,fun i => ⟨(shape i).1,(shape i).2.1⟩,q,hq,sz,run,
    Nat.le_refl _,Nat.le_refl _,Nat.le_refl _,Nat.min_le_left _ _,pos,safe,?_⟩⟩
  refine Nat.le_trans (Nat.le_of_eq count) ?_
  rw [Nat.mul_assoc 8 n]
  exact Nat.mul_le_mul_left _ (steps _ _)

end ThinMatmul.MultiState
