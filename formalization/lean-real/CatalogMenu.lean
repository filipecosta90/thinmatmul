import CatalogCover
import FiniteCatalog
import CatalogErase

/-! All three lists of base descriptions are independent of x. A
menu tries each triple once. The only size-dependent inputs to the
resulting routines are integers. -/
namespace ThinMatmul.Cascade.Compile
open BudgetTransfer Grid ShortListScale
variable {n n₁ n₂ L C d : ℕ} {δ A ρ : ℝ}

structure Menu (n n₁ n₂ C L : ℕ) where
  cap : ℝ
  price : cap = catalogCost L C
  top : List (Station n C L)
  mid : List (Station n₁ C L)
  bot : List (Station n₂ C L)

/-- Freeze the finite seed data before applying any of the powers.
Only the book is read by the size-dependent compiler. -/
def Station.packed (p : Station n C L) (q : ℕ) (h : Φ n ≤ q) :
    Realized n q L p.label (catalogCost L C) :=
  (Flat.flatten p.cat).build (Flat.flatten_valid p.cat) q h

def rated (A : ℝ) (e : A = catalogCost L C) (p : Station n C L) : Reader n L p.label A :=
  fun q h => e.symm ▸ p.packed q h

def runThree (A : ℝ) (e : A = catalogCost L C) (a : Station n C L) (b : Station n₁ C L) (c : Station n₂ C L) : Runtime 3 :=
  extend (rated A e a) (extend (rated A e b) (extend (rated A e c) empty))

def Menu.routines (m : Menu n n₁ n₂ C L) : List (Runtime 3) :=
  cross m.top (cross m.mid m.bot Prod.mk) (fun a v => runThree m.cap m.price a v.1 v.2)

theorem Menu.count (m : Menu n n₁ n₂ C L) :
    m.routines.length = m.top.length * (m.mid.length*m.bot.length) := by
  rw [routines,length_cross,length_cross]

noncomputable def Station.read (e : Station n C L) (near : |e.label-ρ| ≤ 1/n) (lo : 0 ≤ ρ) (hi : ρ ≤ 1) :
    Reader n L ρ (catalogCost L C + 2) :=
  fun q h => shift (e.packed q h) (by have := e.cat.large;omega) near lo hi e.cat.lo e.cat.hi

theorem runThree_eq (a : Station n C L) (b : Station n₁ C L) (c : Station n₂ C L)
    (ha : |a.label-ρ| ≤ 1/n) (hb : |b.label-ρ| ≤ 1/n₁) (hc : |c.label-ρ| ≤ 1/n₂)
    (lo : 0 ≤ ρ) (hi : ρ ≤ 1) :
    runThree (catalogCost L C) rfl a b c =
      (layers n n₁ n₂ (a.read ha lo hi) (b.read hb lo hi) (c.read hc lo hi)).run := by
  have e : empty = (Book.stop (L:=L) (ρ:=ρ) (A:=catalogCost L C + 2)).run := by
    funext i j xs
    rw [Book.run]
    rfl
  have aux {l d : ℕ} (p : Station l C L) (near : |p.label-ρ| ≤ 1/l)
      (t : Book L ρ (catalogCost L C + 2) d) :
      extend p.packed t.run = (Book.more l (p.read near lo hi) t).run :=
    extend_eq p.packed (by have := p.cat.large;omega) p.cat.lo p.cat.hi t near lo hi
  change extend a.packed (extend b.packed (extend c.packed empty)) = _
  rw [e,aux c hc,aux b hb,aux a ha]
  rfl

end ThinMatmul.Cascade.Compile
