import ThinMatmul.PackedRestrictionBranch
import ThinMatmul.PackedHistorySeparation

/-!
A node holds one of the three legs and separates the other two.
Each child has its own intermediate tensor and may change all later
maps, including the order of active roots.
-/
namespace ThinMatmul.PackedRestriction
open Lean.Grind MultiTensor PackedHistory
universe u
variable {K : Type u} [CommRing K] {w : Batch} {l : List Batch}
  {T U C : Tensor K} {D : PackedHistory.Rank w → Tensor K}

def legs {I : Type} (i j k : I) : Triple I := fun a =>
  if a = 0 then i else if a = 1 then j else k

theorem legs_ext {I : Type} (x : Triple I) : legs (x 0) (x 1) (x 2) = x := by
  funext a
  have h : a = 0 ∨ a = 1 ∨ a = 2 := by omega
  rcases h with rfl|rfl|rfl <;> rfl

def Readers (i j k : PackedHistory.Rank w) :=
  legs i j k w.left = legs i j k w.right

structure Node {w : Batch} (T : Tensor K) (D : PackedHistory.Rank w → Tensor K) where
  step : ∀ i, Restriction T (D i)
  zero : ∀ i j k, ¬Readers i j k → ∀ x ∈ (D i).xs, ∀ y ∈ (D j).ys, ∀ z ∈ (D k).zs,
    T.form ((step i).maps.left x) ((step j).maps.right y) ((step k).maps.out z) = 0

namespace Siblings

def holdX (s : Siblings T D) (e : w.held = 0) : Node T D where
  step := s.step
  zero i j k ne := s.zero i j k (fun h => ne (by
    unfold Readers Batch.left Batch.right; rw [e]; exact h))

def holdZ (s : Siblings T D) (e : w.held = 2) :
    Node T.cycle (fun i => (D i).cycle) where
  step i := (s.step i).cycle
  zero i j k ne x hx y hy z hz :=
    (T.cycle_form _ _ _).trans (s.zero k i j (fun h => ne (by
      unfold Readers Batch.left Batch.right; rw [e]; exact h)) z hz x hx y hy)

def holdY (s : Siblings T D) (e : w.held = 1) :
    Node T.cycle.cycle (fun i => (D i).cycle.cycle) where
  step i := (s.step i).cycle.cycle
  zero i j k ne x hx y hy z hz :=
    (T.cycle.cycle_form _ _ _).trans ((T.cycle_form _ _ _).trans
      (s.zero j k i (fun h => ne (by unfold Readers Batch.left Batch.right; rw [e]; exact h))
        y hy z hz x hx))

end Siblings

def Compatible : {l : List Batch} → History l → History l → History l → Prop
  | [], _, _, _ => True
  | _::_, (i,x), (j,y), (k,z) =>
      Readers i j k ∧ (i = j → j = k → Compatible x y z)

structure Tree (l : List Batch) (T C : Tensor K) where
  run : ∀ _ : History l, Restriction T C
  blocked : ∀ i j k, ¬Compatible i j k → ∀ x ∈ C.xs, ∀ y ∈ C.ys, ∀ z ∈ C.zs,
    T.form ((run i).maps.left x) ((run j).maps.right y) ((run k).maps.out z) = 0

namespace Tree

def leaf (f : Restriction T C) : Tree [] T C where
  run _ := f
  blocked _ _ _ ne := (ne trivial).elim

def prepend (G : Tree l T C) (f : Restriction U T) : Tree l U C where
  run i := f.thenDo (G.run i)
  blocked i j k ne x hx y hy z hz :=
    (Maps.apply f.valid _ _ _).trans (G.blocked i j k ne x hx y hy z hz)

def post (G : Tree l T C) (g : ∀ _ : History l, Restriction C U) : Tree l T U where
  run i := (G.run i).thenDo (g i)
  blocked i j k ne x _ y _ z _ := continued _ _ _ _ _ _ (G.blocked i j k ne) x y z

def branch (S : Node T D) (G : ∀ i, Tree l (D i) C) : Tree (w::l) T C where
  run i := (S.step i.1).thenDo ((G i.1).run i.2)
  blocked := by
    rintro ⟨i,p⟩ ⟨j,q⟩ ⟨k,r⟩ h x hx y hy z hz
    by_cases hit : Readers i j k
    · have bad : ¬(i = j → j = k → Compatible p q r) := fun eq => h ⟨hit,eq⟩
      by_cases a : i = j
      · subst j
        by_cases b : i = k
        · subst k
          exact (Maps.apply (S.step i).valid _ _ _).trans
            ((G i).blocked p q r (fun eq => bad (fun _ _ => eq)) x hx y hy z hz)
        · exact (bad (fun _ e => (b e).elim)).elim
      · exact (bad (fun e _ => (a e).elim)).elim
    · exact continued (S.step i) (S.step j) (S.step k) ((G i).run p)
        ((G j).run q) ((G k).run r) (S.zero _ _ _ hit) x y z

end Tree
end ThinMatmul.PackedRestriction
