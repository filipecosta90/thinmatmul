import ColumnXBundle

/-! Tensor products of short bundles reuse the same physical array,
including the same reserved copy indices. Each stage only changes
which of the coordinates form the passive index. -/
namespace ThinMatmul.IntegralAlgebra.ColumnX
open Initial (radius reserve width)
open SpareCopies
open Population (ell)
open SingleRun.Spare (reserved)
open IntegralLayers (exponent raw)
open WindowPower (budget)
open PackedFourier.X (join join_onto)
noncomputable section
attribute [local instance] Lean.Grind.Semiring.natCast
variable {m n D N b k : ℕ} {hm : 0 < m} {B S T : Type}

variable (l r : List (Axis hm))

theorem join_eq (x y : coords l) (i j : coords r) :
    join l r x i = join l r y j ↔ x = y ∧ i = j := by
  induction l with
  | nil =>
    change i = j ↔ x = y ∧ i = j
    rw [show x = y by rfl]
    simp
  | cons a l ih =>
    change (x.1,join l r x.2 i) = (y.1,join l r y.2 j) ↔
      (x.1,x.2) = (y.1,y.2) ∧ i = j
    rw [Prod.mk.injEq,Prod.mk.injEq,ih,and_assoc]

theorem tensor_join (v : coords (l++r) → K hm) (x : coords l) (y : coords r) :
    tensor (l++r) v (join l r x y) =
      tensor l (fun i => tensor r (fun j => v (join l r i j)) y) x := by
  induction l with
  | nil => rfl
  | cons a l ih =>
    change a.A.f (fun i => tensor (l++r) (fun z => v (i,z)) (join l r x.2 y)) x.1 = _
    simp only [ih]
    rfl

def alongRight (f : Address (l++r) B n D ↪ Fin N) : Address r (B × coords l) n D ↪ Fin N where
  toFun y := f (y.1.1,y.2.1,join l r y.1.2 y.2.2)
  inj' := by
    rintro ⟨⟨b,x⟩,u,i⟩ ⟨⟨c,y⟩,v,j⟩ e
    obtain ⟨h,eq⟩ := Prod.mk.inj (f.injective e)
    obtain ⟨g,eq⟩ := Prod.mk.inj eq
    obtain ⟨hx,hi⟩ := (join_eq l r x y i j).mp eq
    exact Prod.ext (Prod.ext h hx) (Prod.ext g hi)

def alongLeft (f : Address (l++r) B n D ↪ Fin N) : Address l (B × coords r) n D ↪ Fin N where
  toFun y := f (y.1.1,y.2.1,join l r y.2.2 y.1.2)
  inj' := by
    rintro ⟨⟨b,x⟩,u,i⟩ ⟨⟨c,y⟩,v,j⟩ e
    obtain ⟨h,eq⟩ := Prod.mk.inj (f.injective e)
    obtain ⟨g,eq⟩ := Prod.mk.inj eq
    obtain ⟨hi,hx⟩ := (join_eq l r i j x y).mp eq
    exact Prod.ext (Prod.ext h hx) (Prod.ext g hi)

/-- The bound on the number of bundles includes the empty last
bundle, which can rewire an otherwise empty family of factors. -/
def Realizes (n D t : ℕ) : Prop :=
  ∀ (B : Type) (b N : ℕ), (B ≃ Fin b) → ∀ src dst : Address l B n D ↪ Fin N,
    b * padded n D * volume l ≤ N →
    ∃ f : Program hm n D N,
      f.fs.length = 6*l.length+4*t ∧
      exponent f.fs = (6*l.length+2*t)*radius n ∧
      budget f.bs = (8*ell n+2)*t ∧ f.Small (n^29) ∧
      ∀ (v : Fin N → K hm) (r : B) (j : Fin (reserved n D)) (x : coords l),
        Layer.run (raw f.fs) v (dst (r,j,x)) = tensor l (fun i => v (src (r,j,i))) x

variable (hn : 513 ≤ n) (hu : D ≤ n^5) (small : m ≤ 2^SmoothOrders.commonBits n)

include hn hu small in
theorem one (q : Good n l) (fit : l.length ≤ D*ell n^2) :
    Realizes l n D 1 := by
  intro B b N e src dst enough
  obtain ⟨a,c,w,u⟩ := job_cost l hn hu q fit e src dst enough small
  refine ⟨_,a,c,?_,u,job_run l hn hu q fit e src dst enough⟩
  rw [mul_one]
  exact w

theorem Realizes.pair {s t : ℕ}
    (hl : Realizes l n D s) (hr : Realizes r n D t) (ql : Good n l) (qr : Good n r) :
    Realizes (l++r) n D (s+t) := by
  intro B b N e src dst enough
  rw [volume,List.map_append,List.prod_append] at enough
  change b*padded n D*(volume l*volume r) ≤ N at enough
  have fitL : b*volume r*padded n D*volume l ≤ N := (le_of_eq (by ac_rfl :
    b*volume r*padded n D*volume l = b*padded n D*(volume l*volume r))).trans enough
  have fitR : b*volume l*padded n D*volume r ≤ N := (le_of_eq (by ac_rfl :
    b*volume l*padded n D*volume r = b*padded n D*(volume l*volume r))).trans enough
  let left := (e.prodCongr (numbering r qr)).trans finProdFinEquiv
  let right := (e.prodCongr (numbering l ql)).trans finProdFinEquiv
  obtain ⟨y,y₁,y₂,y₃,y₄,ye⟩ := hr _ _ _ right (alongRight l r src) (alongRight l r dst) fitR
  obtain ⟨x,x₁,x₂,x₃,x₄,xe⟩ := hl _ _ _ left (alongLeft l r dst) (alongLeft l r dst) fitL
  refine ⟨y.append x,?_,?_,?_,y₄.append x₄,?_⟩
  · rw [show (y.append x).fs = y.fs ++ x.fs from rfl,List.length_append,
      List.length_append,y₁,x₁]
    ring
  · have e : exponent (y.append x).fs = exponent y.fs + exponent x.fs := by
      simp only [Graded.append,exponent,List.map_append,List.sum_append]
    rw [e,y₂,x₂,List.length_append]
    ring
  · rw [Graded.cost,y₃,x₃]
    ring
  · intro v a j z
    obtain ⟨i,u,rfl⟩ := join_onto l r z
    rw [show raw (y.append x).fs = raw y.fs ++ raw x.fs from List.map_append,
      Layer.run_append,tensor_join]
    refine (xe _ (a,u) j i).trans ?_
    exact congrArg (fun v => tensor l v i) (funext (fun k => ye v (a,k) j u))

include hn hu small in
theorem realize_parts (ls : List (List (Axis hm))) (q : Good n ls.flatten)
    (fit : ∀ a ∈ ls, a.length ≤ D*ell n^2) :
    Realizes ls.flatten n D (ls.length+1) := by
  induction ls with
  | nil => exact one [] hn hu small q (Nat.zero_le _)
  | cons a ls ih =>
    have h : Good n a := fun u e => q _ (List.mem_append_left _ e)
    have j : Good n ls.flatten := fun u e => q _ (List.mem_append_right _ e)
    rw [List.flatten_cons,List.length_cons,add_comm (ls.length+1) 1]
    exact Realizes.pair _ _ (one a hn hu small h (fit _ List.mem_cons_self))
      (ih j (fun u e => fit _ (List.mem_cons_of_mem _ e))) h j

include hn hu small in
theorem realize (pos : 0 < D) (q : Good n l) :
    ∃ t : ℕ, t*(D*ell n^2) ≤ l.length + 2*(D*ell n^2) ∧ Realizes l n D t := by
  have hp := Nat.mul_pos pos (Nat.pow_pos (Population.ell_pos n) (n:=2))
  have h := BlockVariance.parts_flat hp l
  refine ⟨(BlockVariance.parts (D*ell n^2) l).length+1,?_,?_⟩
  · rw [Nat.succ_mul]
    have := BlockVariance.parts_count hp l
    omega
  · have u := realize_parts hn hu small (BlockVariance.parts (D*ell n^2) l) (h.symm ▸ q)
      (BlockVariance.parts_short hp l)
    rw [h] at u
    exact u

end
end ThinMatmul.IntegralAlgebra.ColumnX
