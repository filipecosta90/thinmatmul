import CatalogMenu

/-! The routine lists are fixed in advance. A search checks the
requested width, the work and the number of products on each trial. -/
namespace ThinMatmul.Cascade.Compile
open BudgetTransfer Grid ShortListScale
variable {n n₁ n₂ L C d a b K W R : ℕ} {δ A ρ : ℝ}

def scan (a b K W R : ℕ) : List (Runtime 3) → Option (Answer a b 3 K W R)
  | [] => none
  | f::fs =>
    match search f a b K W R (trials 3 (a*b)) with
    | some p => some p
    | none => scan a b K W R fs

theorem scan_ok (fs : List (Runtime 3)) (t : Book L ρ A 3) (mem : t.run ∈ fs)
    (hit : ∃ p, t.choose a b K W R = some p) :
    ∃ u, scan a b K W R fs = some u := by
  induction fs with
  | nil => simp at mem
  | cons f fs ih =>
    rw [scan]
    rcases List.mem_cons.mp mem with rfl|h
    · obtain ⟨p,e⟩ := hit
      unfold Book.choose at e
      rw [search_eq,e]
      exact ⟨_,rfl⟩
    · split
      · exact ⟨_,rfl⟩
      · exact ih h

def useStrips (x : Strip δ n C L) (y : Strip δ n₁ C L)
    (z : Strip δ n₂ C L) (price : ℝ) (ok : price = catalogCost L C) :
    Menu n n₁ n₂ C L := ⟨price,ok,x.stations,y.stations,z.stations⟩

set_option maxHeartbeats 1200000 in
theorem covers (x : Strip δ n C L) (y : Strip δ n₁ C L) (z : Strip δ n₂ C L)
    (hd : 0 < δ) (lo : δ ≤ ρ) (hi : ρ ≤ 1-δ) :
    ∃ (a : Reader n L ρ (catalogCost L C + 2)) (b : Reader n₁ L ρ (catalogCost L C + 2))
      (c : Reader n₂ L ρ (catalogCost L C + 2)),
    (layers n n₁ n₂ a b c).run ∈ (useStrips x y z (catalogCost L C) rfl).routines := by
  obtain ⟨i,mi,ni⟩ := x.near _ lo hi
  obtain ⟨j,mj,nj⟩ := y.near _ lo hi
  obtain ⟨k,mk,nk⟩ := z.near _ lo hi
  have lb := hd.le.trans lo
  have ub : ρ ≤ 1 := by linarith
  refine ⟨i.read ni lb ub,j.read nj lb ub,k.read nk lb ub,?_⟩
  rw [← runThree_eq]
  unfold Menu.routines
  apply mem_cross (x:=i) (y:=(j,k)) _ mi
  exact mem_cross Prod.mk mj mk

end ThinMatmul.Cascade.Compile
