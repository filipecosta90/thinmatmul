import WindowMany

/-! The actual cleared digit tables of the two readers. Entries are
numbered by the old and new mixed-radix coordinates. Input port i
uses lane i, and row i has a zero main term on lane i, followed by
the tabulated coefficients in increasing input-port order. -/
set_option autoImplicit false
set_option cleanup.letToHave false
set_option maxHeartbeats 820000
namespace ThinMatmul.IntegralAlgebra.Recover
open PackedBranch (Job)
open PackedBranch.Parallel (Method)
open VectorBranch IntegralLayers
attribute [local instance high] wired
variable {m P B u v : ℕ} {hm : 0 < m} {j : Job} {X Y : Type}

structure Page (m : ℕ) where
  src : ℕ
  rows : List (List (E m))

def Page.Bounds (P B : ℕ) (p : Page m) : Prop :=
  p.src ≤ p.rows.length ∧ p.rows.length ≤ P ∧
    ∀ r ∈ p.rows, r.length = p.src ∧ ∀ x ∈ r, Height (SmoothOrders.orders m) x (2^B)

def record (x : X ≃ Fin u) (y : Y ≃ Fin v) (F : Y → X → K hm) : Page m :=
  ⟨v,List.ofFn (fun i => List.ofFn fun j => integral hm (F (y.symm j) (x.symm i)))⟩

theorem record_bound (x : X ≃ Fin u) (y : Y ≃ Fin v) (le : v ≤ u) (sm : u ≤ P)
    (F : Y → X → K hm) (h : ∀ i j, Bound (2^B) (F i j)) :
    Page.Bounds P B (record x y F) := by
  simp only [Page.Bounds,record,List.length_ofFn,List.mem_ofFn,le,sm,true_and]
  rintro r ⟨i,rfl⟩
  refine ⟨List.length_ofFn,?_⟩
  intro z hz
  obtain ⟨j,rfl⟩ := List.mem_ofFn.mp hz
  exact (lift (h _ _)).2

def Page.Lists (x : X ≃ Fin u) (y : Y ≃ Fin v) (p : Page m)
    {F : Y → X → K hm} (c : VectorBranch.Circuit hm P B X Y F) : Prop :=
  p.src = v ∧ p.rows.length = u ∧
  (∀ i, (x (c.entry i)).val = (y i).val) ∧
  ∃ f : Layer.Step (E m) X P, cleared c.fs = [f] ∧ ∀ i,
    (f i).main = (i,0) ∧
    (f i).extra.map (fun e => (x e.1).val) = List.range v ∧
    p.rows[(x i).val]? = some ((f i).extra.map Prod.snd)

theorem record_lists (x : X ≃ Fin u) (y : Y ≃ Fin v) (le : v ≤ u) (sm : u ≤ P)
    (F : Y → X → K hm) (h : ∀ i j, Bound (2^B) (F i j)) :
    Page.Lists x y (record x y F) (serial x y le sm F h) := by
  refine ⟨rfl,List.length_ofFn,fun i => ?_,_,rfl,?_⟩
  · change (x (x.symm _)).val = _
    rw [Equiv.apply_symm_apply]
    rfl
  intro i
  simp only [Factor.cleared,VectorBranch.Circuit.digit,coeffs,Coeff.integral,
    Lean.Grind.Semiring.pow_zero,Lean.Grind.Semiring.one_mul,
    Function.comp_def,Equiv.apply_symm_apply,Fin.val_castLE,record,List.map_ofFn]
  constructor
  · trivial
  · simp [show (List.ofFn fun i : Fin v => i.val) = List.range v by
          apply List.ext_getElem <;> simp]

def tables (z : Method (K hm) j) (w : ℕ) : Page m × Page m :=
  (record (before z w (j.b+j.r)) (after z w (lenY j)) (right z w),
    record (before z w (j.b+j.r+j.a)) (after z w (lenZ j)) (out z w))


theorem tables_ok (z : Method (K hm) j) (w : ℕ) (fit : Routed.Fits P B z w) :
    let c := localRuns z w fit
    let t := tables z w
    Page.Bounds P B t.1 ∧ Page.Bounds P B t.2 ∧
    Page.Lists (before z w (j.b+j.r)) (after z w (lenY j)) t.1 c.y.data ∧
    Page.Lists (before z w (j.b+j.r+j.a)) (after z w (lenZ j)) t.2 c.z.data := by
  have size : ReaderSwap.p z.second z.n*j.r = j.b+j.c+j.a := by rw [z.count,j.size]
  have ly := local_size z w (j.b+j.r) (lenY j) (by
    simp only [lenY,ite_true,Bool.false_eq_true,ite_false]
    rw [Nat.mul_add _ j.b,size]
    ring)
  have lz := local_size z w (j.b+j.r+j.a) (lenZ j) (by
    simp only [lenZ,ite_true,Bool.false_eq_true,ite_false]
    rw [Nat.mul_add _ (j.b+j.r) j.a,Nat.mul_add _ j.b j.r,size]
    ring)
  have sy := (Nat.mul_le_mul_right _ (Nat.le_add_right _ j.a)).trans fit.2
  have hy (y : SrcY z w) (x : DstY z w) : Bound (2^B) (right z w y x) := by
    rw [right_eq]
    exact (fit.1 y.1).1 y.2 x
  have hz (y : SrcZ z w) (x : DstZ z w) : Bound (2^B) (out z w y x) := by
    rw [out_eq]
    exact (fit.1 y.1).2 y.2 x
  exact ⟨record_bound _ _ ly sy _ hy,record_bound _ _ lz fit.2 _ hz,
    record_lists (before z w _) (after z w (lenY j)) ly sy _ hy,
    record_lists (before z w _) (after z w (lenZ j)) lz fit.2 _ hz⟩

end ThinMatmul.IntegralAlgebra.Recover
