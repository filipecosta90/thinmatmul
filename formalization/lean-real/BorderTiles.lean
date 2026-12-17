import BorderCopies
import SeedDiagonal

/-! Independent tiling. Distinct tiles of one matrix use disjoint
width coordinates. Then the copy index can carry an arbitrary outer
border formula. -/
set_option autoImplicit false
set_option maxHeartbeats 980000
noncomputable section
namespace ThinMatmul.Border
universe u
variable {K : Type u} [Field K] {a b c d e f A B C m n r q : ℕ}

private theorem paired {p g : ℕ} {x y : Fin (p*g)} :
    x = y ↔ (divmod p g x).1 = (divmod p g y).1 ∧
      (divmod p g x).2 = (divmod p g y).2 := by
  rw [← Prod.ext_iff,(divmod p g).apply_eq_iff_eq]

theorem crop (K : Type u) [Field K] (x : a ≤ A) (y : b ≤ B) (z : c ≤ C) :
    Deg (multiplication K A B C) (multiplication K a b c) := by
  refine Deg.select (fun i => (Fin.castLE x i.1,Fin.castLE y i.2))
    (fun j => (Fin.castLE y j.1,Fin.castLE z j.2))
    (fun k => (Fin.castLE x k.1,Fin.castLE z k.2)) ?_
  rintro ⟨i,j⟩ ⟨u,v⟩ ⟨w,r⟩
  simp [multiplication]

theorem tile (K : Type u) [Field K] (x : m*a ≤ A) (y : n*b ≤ B) (z : m*n*c ≤ C) :
    Deg (multiplication K A B C) ((multiplication K a b c).prod (diag K (m*n))) := by
  let h := divmod m n
  refine Deg.select
    (fun i => (pack x (h i.2).1 i.1.1,pack y (h i.2).2 i.1.2))
    (fun j => (pack y (h j.2).2 j.1.1,pack z j.2 j.1.2))
    (fun k => (pack x (h k.2).1 k.1.1,pack z k.2 k.1.2)) ?_
  rintro ⟨⟨i,j⟩,p⟩ ⟨⟨u,v⟩,s⟩ ⟨⟨w,r⟩,t⟩
  have eq : p = s ↔ (h p).1 = (h s).1 ∧ (h p).2 = (h s).2 := paired
  simp only [multiplication,Tensor.prod,diag,pack_eq]
  split_ifs <;> simp <;> grind

theorem multiply (K : Type u) [Field K] (a b c d e f : ℕ) :
    Deg ((multiplication K a b c).prod (multiplication K d e f)) (multiplication K (a*d) (b*e) (c*f)) := by
  let x := divmod a d
  let y := divmod b e
  let z := divmod c f
  refine Deg.select
    (fun i => (((x i.1).1,(y i.2).1),(x i.1).2,(y i.2).2))
    (fun j => (((y j.1).1,(z j.2).1),(y j.1).2,(z j.2).2))
    (fun k => (((x k.1).1,(z k.2).1),(x k.1).2,(z k.2).2)) ?_
  rintro ⟨i,j⟩ ⟨u,v⟩ ⟨w,r⟩
  have ex : i = w ↔ (x i).1 = (x w).1 ∧ (x i).2 = (x w).2 := paired
  have ey : j = u ↔ (y j).1 = (y u).1 ∧ (y j).2 = (y u).2 := paired
  have ez : v = r ↔ (z v).1 = (z r).1 ∧ (z v).2 = (z r).2 := paired
  simp only [multiplication,Tensor.prod,ex,ey,ez]
  split_ifs <;> simp <;> grind

theorem outer (h : Ranked r (multiplication K d e f)) (room : r ≤ q) :
    Deg ((multiplication K a b c).prod (diag K q)) (multiplication K (a*d) (b*e) (c*f)) :=
  ((Deg.refl _).prod (h.mono room)).trans (multiply ..)

theorem Ranked.tiles (h : Ranked r (multiplication K A B C))
    (x : m*a ≤ A) (y : n*b ≤ B) (z : m*n*c ≤ C)
    (k : Ranked q (multiplication K d e f)) (room : q ≤ m*n) :
    Ranked r (multiplication K (a*d) (b*e) (c*f)) :=
  h.transfer ((tile K x y z).trans (outer k room))

theorem Ranked.multiply (h : Ranked r (multiplication K a b c)) (g : Ranked q (multiplication K d e f)) :
    Ranked (r*q) (multiplication K (a*d) (b*e) (c*f)) := (h.prod g).transfer (Border.multiply ..)
end ThinMatmul.Border
