import ThinMatmul.PanelRecovery

/-!
# One array in many layouts (Appendix A)

Rows and columns use keys with complementary free sets. Each cross term
is grouped globally, before selecting its output row. Thus there is one
correction product per occupied pair of row and column, and this product
is not recomputed for different rows.
-/

namespace ThinMatmul.Panel
open Lean.Grind ThinMatmul.DisjointRecovery ThinMatmul.Universal
universe u v w
variable {t : Nat} {D H I J : Type} {U : Type u} {V : Type v} {W : Type w}

def compl (C : Mask t) : Mask t := fun i => !(C i)

def hide (C : Mask t) (k : Key t D) : Key t D := fun i => if C i then none else k i

theorem hide_left (C A : Mask t) (x : Word t D) :
    hide C (clip (diff C A) x) = clip C x := by
  funext i
  cases a : C i <;> simp [hide, clip, diff, a]

theorem hide_right (C A : Mask t) (x : Word t D) :
    hide (compl A) (clip (diff C A) x) = clip (compl A) x := by
  funext i
  cases a : A i <;> simp [hide, clip, diff, compl, a]

theorem clip_pair (C A : Mask t) (x y : Word t D) :
    clip (diff C A) x = clip (diff C A) y ↔
    clip C x = clip C y ∧ clip (compl A) x = clip (compl A) y := by
  constructor
  · intro h
    exact ⟨by rw [← hide_left C A, h, hide_left],
      by rw [← hide_right C A, h, hide_right]⟩
  · simp only [clip_eq]
    rintro ⟨hl,hr⟩ i hi
    cases a : C i
    · exact hl i a
    · cases b : A i
      · simp [diff,a,b] at hi
      · exact hr i (by simp [compl,b])

def groups [DecidableEq D] (xs : List (Word t D)) (C A : Mask t) :=
  image xs (clip (diff C A))

theorem groups_stored [DecidableEq D] (xs : List (Word t D)) (C A : Mask t)
    (sep : t ≤ 8 * card (diff C A)) (k : Key t D) (hk : k ∈ groups xs C A) :
    t ≤ 8 * card (free k) := by
  obtain ⟨x,_,rfl⟩ := (mem_image ..).mp hk
  rw [free_clip]
  exact sep

section Sums
variable [IntModule U] [IntModule V] [IntModule W]

theorem regroup_linear [DecidableEq J] (l : List I) (f : I → J)
    (x : I → U) (m : J → U → W) (hm : ∀ j a b, m j (a+b) = m j a + m j b) :
    total (image l f) (fun k => m k (fiber l f x k)) =
      total l (fun i => m (f i) (x i)) := by
  have zero : ∀ j, m j 0 = 0 := by
    intro j
    have a := hm j 0 0
    rw [AddCommMonoid.zero_add] at a
    grind
  let g := fun k i => if f i = k then m (f i) (x i) else 0
  refine Eq.trans ?_ ((exchange (image l f) l g).trans ?_)
  · apply total_congr
    intro k _
    rw [fiber, through_total _ _ _ (hm k)]
    apply total_congr
    intro i _
    unfold g
    split <;> grind
  · apply total_congr
    intro i hi
    have mem : f i ∈ image l f := (mem_image ..).mpr ⟨i,hi,rfl⟩
    exact (total_delta (image l f) (uniq_nodup _) (f i) _).trans (ite_eq_left mem)

variable [DecidableEq D] (μ : Biadditive U V W) (xs : List (Word t D))

/-- Direct definition of a single matrix-vector product. -/
def action (C : Mask t) (X : Word t D → U) (y : Key t D → V) (r : Key t D) :=
  total xs (fun i => if clip C i = r then μ.apply (X i) (y (clip (compl C) i)) else 0)

theorem action_add (C : Mask t) (X Z : Word t D → U) (y : Key t D → V) (r : Key t D) :
    action μ xs C (fun i => X i + Z i) y r =
      action μ xs C X y r + action μ xs C Z y r := by
  unfold action
  rw [← total_add]
  apply total_congr
  intro i _
  split <;> simp only [μ.left, AddCommMonoid.zero_add]

/-- These table entries are the only correction products. -/
def correctionProduct (X : Word t D → U) (A : Mask t) (y : Key t D → V)
    (k : Key t D) :=
  μ.apply (marginal xs X k) (y (hide (compl A) k))

def correction (X : Word t D → U) (C A : Mask t) (y : Key t D → V)
    (r : Key t D) :=
  total (groups xs C A) (fun k => if hide C k = r then
    correctionProduct μ xs X A y k else 0)

/-- The unwanted term for row layout C and column layout A is precisely
    one grouped product per label. The grouping does not depend on r. -/
theorem correction_eq (X : Word t D → U) (C A : Mask t) (y : Key t D → V)
    (r : Key t D) :
    correction μ xs X C A y r =
      total xs (fun i => if clip C i = r then μ.apply (X i) (y (clip (compl A) i)) else 0) := by
  let m := fun (k : Key t D) (a : U) =>
    if hide C k = r then μ.apply a (y (hide (compl A) k)) else 0
  have hm : ∀ j a b, m j (a+b) = m j a + m j b := by
    intro j a b
    unfold m
    split <;> simp only [μ.left, AddCommMonoid.zero_add]
  refine Eq.trans ?_ ((regroup_linear xs (clip (diff C A)) X m hm).trans ?_)
  · apply total_congr
    intro k hk
    obtain ⟨z,_,rfl⟩ := (mem_image ..).mp hk
    simp only [m, correctionProduct, marginal, free_clip]
  · simp only [m, hide_left, hide_right]

variable (hs : List H) (C : H → Mask t)
    (X : Word t D → U) (Y : H → Key t D → V)

/-- Shared across all layouts and all output rows. -/
def mainProduct (i : Word t D) : W :=
  μ.apply (X i) (total hs (fun h => Y h (clip (compl (C h)) i)))

def aggregate (j : H) (r : Key t D) :=
  total xs (fun i => if clip (C j) i = r then mainProduct μ hs C X Y i else 0)

theorem aggregate_eq (j : H) (r : Key t D) :
    aggregate μ xs hs C X Y j r =
      total hs (fun h => correction μ xs X (C j) (C h) (Y h) r) := by
  simp only [aggregate, correction_eq]
  rw [exchange hs xs (fun h i => if clip (C j) i = r then
    μ.apply (X i) (Y h (clip (compl (C h)) i)) else 0)]
  apply total_congr
  intro i _
  simp only [mainProduct, through_total _ _ _ (μ.right _)]
  by_cases hi : clip (C j) i = r <;> simp [hi,total_zero]

variable [DecidableEq H]

def layouts (j : H) (r : Key t D) :=
  aggregate μ xs hs C X Y j r -
    total (hs.filter (fun h => decide (h ≠ j)))
      (fun h => correction μ xs X (C j) (C h) (Y h) r)

theorem layouts_correct (distinct : hs.Nodup) (j : H) (hj : j ∈ hs) (r : Key t D) :
    layouts μ xs hs C X Y j r = action μ xs (C j) X (Y j) r := by
  rw [layouts, aggregate_eq, total_filter, ← total_sub]
  refine Eq.trans ?_ ((total_delta hs distinct j _).trans (ite_eq_left hj))
  apply total_congr
  intro h _
  by_cases eq : h = j
  · subst h
    simp [correction_eq, action, AddCommGroup.sub_eq_add_neg, AddCommGroup.neg_zero,
      AddCommMonoid.add_zero]
  · simp only [eq, ne_eq, not_false_eq_true, decide_true, ite_true, Ne.symm eq, ite_false]
    grind

end Sums

end ThinMatmul.Panel
