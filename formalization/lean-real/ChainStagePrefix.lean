import ChainStageLegs
import VectorBranchTree

/-! Sequential blocks can recycle the same physical space. During the
later block the earlier exchange choices are additional passive indices.
A block acts on each fixed prefix, knows the held ranks and may assign
arbitrary input addresses to the reader ranks. -/
namespace ThinMatmul.ChainRows.Prefix
open IntegralAlgebra
open IntegralAlgebra.VectorBranch (Fixed Selected On fixed_cut cut_inj)
open PackedHistory (History Batch)
open PackedBranch (cut)
open IntegralLayers (raw)
open Panel (total total_congr)
open SingleRun.Spare (reserved)
open ColumnX (padded)
open scoped Classical
noncomputable section
variable {m n D C P B d : ℕ} {hm : 0 < m} {l r : List Batch}
  {A S X Y Z : Type} {xs : List X} {ys : List Y} {zs : List Z}
  {s : Schedule S} {u v : Limit}

def paste (r : List Batch) : (l : List Batch) → History l → History r → History (l++r)
  | [],_,y => y
  | _::l,(i,x),y => (i,paste r l x y)

theorem cut_paste (x : History l) (y : History r) : cut r l (paste r l x y) = (x,y) := by
  induction l with
  | nil => cases x; rfl
  | cons _ _ ih =>
    obtain ⟨i,x⟩ := x
    rw [paste,cut,ih]

theorem fixed_paste {a : Fin 3} (x : History (l++r)) (y : History l) (z : History r)
    (hy : Fixed a (cut r l x).1 y) (hz : Fixed a (cut r l x).2 z) :
    Fixed a x (paste r l y z) := by
  induction l with
  | nil => exact hz
  | cons _ _ ih =>
    obtain ⟨i,x⟩ := x
    obtain ⟨j,y⟩ := y
    exact ⟨hy.1,ih x y hy.2 hz⟩

def split {a : Fin 3} (x : History (l++r)) :
    Selected a x ≃ Selected a (cut r l x).1 × Selected a (cut r l x).2 where
  toFun z := (⟨(cut r l z.val).1,(fixed_cut x z.val z.property).1⟩,
              ⟨(cut r l z.val).2,(fixed_cut x z.val z.property).2⟩)
  invFun z := ⟨paste r l z.1.val z.2.val,fixed_paste x _ _ z.1.property z.2.property⟩
  left_inv _ := Subtype.ext (cut_inj (cut_paste ..))
  right_inv _ := Prod.ext (Subtype.ext (congrArg Prod.fst (cut_paste ..)))
    (Subtype.ext (congrArg Prod.snd (cut_paste ..)))

abbrev More (head : A → History l) := Σ i, Selected 0 (head i)
abbrev Cells (d : ℕ) (A : Type) (xs : List X) := Fin d × A × On xs

def first (p : A → History (l++r)) (i : A) := (cut r l (p i)).1
def last (p : A → History (l++r)) (i : More (first (l:=l) (r:=r) p)) := (cut r l (p i.1)).2

def expand (p : A → History (l++r)) :
    More p ≃ More (last (l:=l) (r:=r) p) where
  toFun z := let u := split (l:=l) (r:=r) (p z.1) z.2; ⟨⟨z.1,u.1⟩,u.2⟩
  invFun z := ⟨z.1.1,(split (l:=l) (r:=r) (p z.1.1)).symm (z.1.2,z.2)⟩
  left_inv := by
    rintro ⟨i,w⟩
    exact congrArg (Sigma.mk i) ((split (l:=l) (r:=r) (p i)).symm_apply_apply w)
  right_inv := by
    rintro ⟨⟨i,w⟩,v⟩
    exact congrArg (fun t => (⟨⟨i,t.1⟩,t.2⟩ : More (last (l:=l) (r:=r) p)))
      ((split (l:=l) (r:=r) (p i)).apply_symm_apply (w,v))

def one {T : Type} [Zero T] (x y : X) (v : T) := if x = y then v else 0

/-- One block on a family of earlier prefixes. The target fixes the
space available for the other inputs and for *all* scratch registers.
The unit-history test leaves the terminal vector arbitrary. -/
def Parallel (n D C P B : ℕ) (s : Schedule S) (u : Limit)
    (xs : List X) (ys : List Y) (F : History l → Y → X → K hm) : Prop :=
  ∀ (A : Type) (p : A → History l)
    (_ : Cells (padded n D) A xs ↪ S)
    (dst : Cells (reserved n D) A xs ↪ S),
    ∃ (src : Cells (reserved n D) (More p) ys ↪ S)
      (code : Program hm n D C P B s true u),
      ∀ (data : S → K hm) i j (w : Selected 0 (p j)) (v : Y → K hm),
        (∀ (r : Selected 0 (p j)) y, data (src (i,⟨j,r⟩,y)) =
          one w r (v y.val)) →
        ∀ x : On xs, Layer.run (raw code.fs) data (dst (i,j,x)) =
          total ys (fun y => v y * F w.val y x.val)

/-- A second block inherits the first block's space via an ordinary
coordinate injection. The injection concerns no coefficients. -/
def Room (l : List Batch) (xs : List X) (ys : List Y) : Prop :=
  ∀ x : History l, Nonempty ((Σ _ : Selected 0 x, On ys) ↪ On xs)

theorem Room.of_reading {F : History l → Y → X → K hm}
    (h : VectorBranch.Reading P B 0 xs ys F) : Room l xs ys := by
  intro x
  obtain ⟨g,_⟩ := h x
  exact ⟨⟨g.entry,g.inj⟩⟩

def Room.lift (ok : Room l xs ys) (p : A → History l)
    (src : Cells d A xs ↪ S) : Cells d (More p) ys ↪ S where
  toFun z := src (z.1,z.2.1.1,(ok (p z.2.1.1)).some ⟨z.2.1.2,z.2.2⟩)
  inj' := by
    rintro ⟨i,⟨j,w⟩,x⟩ ⟨i',⟨j',w'⟩,x'⟩ e
    obtain ⟨rfl,h⟩ := Prod.mk.inj (src.injective e)
    obtain ⟨rfl,h⟩ := Prod.mk.inj h
    have eq := (ok (p j)).some.injective h
    obtain rfl : w = w' := congrArg Sigma.fst eq
    obtain rfl : x = x' := congrArg (fun t => t.2) eq
    rfl


def regroup (p : A → History (l++r)) (src : Cells d (More (last (l:=l) (r:=r) p)) ys ↪ S) :
    Cells d (More p) ys ↪ S where
  toFun z := src (z.1,expand (l:=l) (r:=r) p z.2.1,z.2.2)
  inj' := by
    intro x y h
    obtain ⟨i,e⟩ := Prod.mk.inj (src.injective h)
    obtain ⟨j,k⟩ := Prod.mk.inj e
    exact Prod.ext i (Prod.ext ((expand (l:=l) (r:=r) p).injective j) k)

theorem regroup_at (p : A → History (l++r))
    (src : Cells d (More (last (l:=l) (r:=r) p)) ys ↪ S)
    (i : Fin d) (j : A) (z : On ys) (v : Selected 0 (first (l:=l) (r:=r) p j))
    (w : Selected 0 (cut r l (p j)).2) :
    regroup p src (i,⟨j,(split (l:=l) (r:=r) (p j)).symm (v,w)⟩,z) =
      src (i,⟨⟨j,v⟩,w⟩,z) := by
  exact congrArg (fun q => src (i,q,z))
    ((expand (l:=l) (r:=r) p).apply_symm_apply ⟨⟨j,v⟩,w⟩)

private theorem nested {T : Type} [Zero T] (e : X ≃ Y × Z) (x : X) (y : Y) (z : Z) (v : T) :
    one x (e.symm (y,z)) v = one (e x).2 z (one (e x).1 y v) := by
  simp only [one,e.eq_symm_apply,Prod.ext_iff]
  by_cases h : (e x).2 = z <;> simp [h]

set_option maxHeartbeats 900000 in
theorem Parallel.append {F : History l → Y → X → K hm} {G : History r → Z → Y → K hm}
    (hf : Parallel n D C P B s u xs ys F) (hg : Parallel n D C P B s v ys zs G)
    (space : Room l xs ys) :
    Parallel n D C P B s (u+v) xs zs (l:=l++r) (fun w z x =>
      total ys (fun y => G (cut r l w).2 z y * F (cut r l w).1 y x)) := by
  intro A p room dst
  let head := first (l:=l) (r:=r) p
  let tail := last (l:=l) (r:=r) p
  obtain ⟨mid,f,runF⟩ := hf A head room dst
  obtain ⟨src,g,runG⟩ := hg (More head) tail (space.lift head room) mid
  refine ⟨regroup p src,f.seq g,?_⟩
  intro data i j w v hv x
  let e := split (a:=0) (l:=l) (r:=r) (p j)
  let k := e w
  rw [show raw (f.seq g).fs = raw g.fs ++ raw f.fs from List.map_append,Layer.run_append]
  let values := fun y => total zs (fun z => v z * G k.2.val z y)
  have intermediate : ∀ (t : Selected 0 (head j)) y,
      Layer.run (raw g.fs) data (mid (i,⟨j,t⟩,y)) =
        one k.1 t (values y.val) := by
    intro t y
    let u := fun z => one k.1 t (v z)
    have hdata : ∀ (q : Selected 0 (tail ⟨j,t⟩)) z,
        data (src (i,⟨⟨j,t⟩,q⟩,z)) = one k.2 q (u z.val) := by
      intro q z
      rw [← regroup_at (l:=l) (r:=r) p src i j z t q,hv]
      exact nested e w t q (v z.val)
    rw [runG _ i ⟨j,t⟩ k.2 u hdata y]
    by_cases h : k.1 = t
    · simp only [u,one,ite_eq_left h,values]
    · simp only [u,one,ite_eq_right h,Lean.Grind.Semiring.zero_mul,Panel.total_zero]
  rw [runF _ i j k.1 values intermediate x]
  refine Eq.trans ?_ ((Panel.exchange ys zs (fun y z =>
    v z * (G k.2.val z y * F k.1.val y x.val))).trans ?_)
  · apply total_congr
    intro y _
    unfold values
    rw [Panel.through_total _ _ (· * F k.1.val y x.val)
      (fun _ _ => Lean.Grind.Semiring.right_distrib ..)]
    exact total_congr _ (fun _ _ => Lean.Grind.Semiring.mul_assoc ..)
  · apply total_congr
    intro z _
    exact (Panel.through_total _ _ (v z * ·) (Lean.Grind.Semiring.left_distrib _)).symm

end
end ThinMatmul.ChainRows.Prefix
