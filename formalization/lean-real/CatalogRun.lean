import CatalogTable
import CascadeStep

/-! Each level of the search supplies just five integers. The data for
the next level are fixed in advance. Invalid combinations are skipped. -/
namespace ThinMatmul.Cascade
open BudgetTransfer ShortListScale
namespace Compile

structure Output (a b d : ℕ) where
  k : ℕ
  pos : 0 < k
  plan : Straight.Script a b k d

inductive Book (L : ℕ) (ρ A : ℝ) : ℕ → Type 1 where
  | stop : Book L ρ A 0
  | more {d : ℕ} (n : ℕ) (reader : ∀ q, Φ n ≤ q → Realized n q L ρ A)
      (tail : Book L ρ A d) : Book L ρ A (d+1)

variable {L q n d a b h w u v : ℕ} {ρ A : ℝ}

abbrev Entry := ℕ × ℕ × ℕ × ℕ × ℕ

def Output.zero (a b : ℕ) : Output a b 0 :=
  ⟨1,by decide,.vector a b⟩

def Output.append (p : Output h w d) (r : Realized n q L ρ A)
    (a b u v : ℕ)
    (good : q ≤ u*v ∧ 0<u ∧ 0<v ∧ 0<h ∧ 0<w ∧
      a ≤ h*r.F.x*u ∧ b ≤ w*r.F.y*v) : Output a b (d+1) :=
  let B := r.batch u v good.1
  let hk := r.valid.fits.nonempty
  ⟨p.k*r.F.k,Nat.mul_pos p.pos hk,
    .stage p.plan r.F.list B.val r.valid.valid B.property.1 B.property.2.1 B.property.2.2.1
      r.valid.fits.copies (hk.trans_le (le_min_iff.mp r.valid.fits.fits).1) hk
      good.2.1 good.2.2.1 good.2.2.2.2.2.1 good.2.2.2.2.2.2
      good.2.2.2.1 good.2.2.2.2.1 p.pos⟩

def Book.run {d : ℕ} (book : Book L ρ A d) (a b : ℕ) (xs : List Entry) : Option (Output a b d) :=
  match book, xs with
  | .stop, _ => some (.zero a b)
  | .more _ _ _, [] => none
  | .more n get t, (q,u,v,h,w)::rest =>
    if large : Φ n ≤ q then
      let r := get q large
      if good : q ≤ u*v ∧ 0<u ∧ 0<v ∧ 0<h ∧ 0<w ∧ a ≤ h*r.F.x*u ∧ b ≤ w*r.F.y*v then
        (t.run h w rest).map (fun p => p.append r a b u v good)
      else none
    else none

theorem Book.run_more (get : ∀ q, Φ n ≤ q → Realized n q L ρ A) (t : Book L ρ A d)
    (large : Φ n ≤ q) (p : Output h w d) (rest : List Entry) (eq : t.run h w rest = some p)
    (good : q ≤ u*v ∧ 0<u ∧ 0<v ∧ 0<h ∧ 0<w ∧
      a ≤ h*(get q large).F.x*u ∧ b ≤ w*(get q large).F.y*v) :
    (Book.more n get t).run a b ((q,u,v,h,w)::rest) =
      some (p.append (get q large) a b u v good) := by
  simp only [run,dite_eq_left large,dite_eq_left good,eq,Option.map_some]

end Compile
end ThinMatmul.Cascade
