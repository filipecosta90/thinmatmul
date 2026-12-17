import ThinMatmul.ReaderSwapVariance

/-!
# The two reader classes on the two moves of Appendix G

On the first move the child-to-parent matrix is lower triangular.
On the second it is inverse transposed. Nonzero entries in either
matrix permit exactly the class transitions used by the routing
lemma. With the swap, they preserve the whole digit or raise its
grade by one.
-/

namespace ThinMatmul.ReaderSwap
open Lean.Grind
universe u
variable {K : Type u} [CommRing K] {n v : Nat} {second : Bool}

/-- A position in the completed copy basis. -/
def entry (hn : 0 < n) (z : Parent K second hn) (k : Fin (n+1)) : Digit second n → K
  | ⟨false,i⟩ => z.1.val (ordinary hn i) k
  | ⟨true,i⟩ => z.2 (i,k)

/-- Place the two classes back at their assigned coordinates before
    applying the shear. -/
def layout (hn : 0 < n) (z : Parent K second hn) (k : Fin (n+1)) (t : Copy second n) :=
  z.1.val t k + load z.2 k t

theorem layout_entry (hn : 0 < n) (z : Parent K second hn)
    (k : Fin (n+1)) (d : Digit second n) :
    layout hn z k (coordinate hn d) = entry hn z k d := by
  obtain ⟨j,i⟩ := d
  cases j with
  | false =>
    have e : load z.2 k (ordinary hn i) = 0 := by
      unfold load
      split
      · rename_i eq
        by_cases h : (ordinary hn i).1.val < a1 second n
        · exact False.elim (ordinary_ne_pivot hn i ⟨_,h⟩
            (Prod.ext (Fin.ext rfl) (Fin.ext eq)))
        · exact absent z.2 _ _ (by omega)
      · rfl
    simp only [coordinate,layout,entry,e]
    grind
  | true =>
    have e : z.1.val (pivot hn i) k = 0 := z.1.property (i,k)
    simp only [coordinate,layout,entry,e,AddCommMonoid.zero_add]
    exact load_pivot hn z.2 k i

theorem shear_add (hn : 0 < n) (x y : Copy second n → K) (t : Copy second n) :
    shear hn (fun s => x s+y s) t = shear hn x t + shear hn y t := by
  cases second with
  | false => rfl
  | true =>
    have h (i : Fin n) : (if low hn i = t then x (pivot (second := true) hn i) +
        y (pivot (second := true) hn i) else 0) =
        (if low hn i = t then x (pivot (second := true) hn i) else 0) +
        (if low hn i = t then y (pivot (second := true) hn i) else 0) := by
      split <;> grind
    simp only [shear,transport,h,Panel.total_add]
    grind

theorem shear_layout (hn : 0 < n) (z : Parent K second hn)
    (k : Fin (n+1)) (t : Copy second n) :
    shear hn (layout hn z k) t = pack z.1.val z.2 t k := by
  unfold layout
  rw [shear_add,shear_ordinary hn _ z.1.property,shear_load]
  rfl

/-- The actual child basis and the dual basis on the other reader
    reproduce the copy dot product on every coefficient. -/
theorem reader_dot (hn : 0 < n) (x : Child K second n)
    (k : Fin (n+1)) (y : Copy second n → K) :
    Panel.total (allCopies second n)
      (fun t => pack (synthesis x.1.val) (coeff x.2) t k * dual hn y t) =
    Panel.total (allCopies second n)
      (fun t => layout hn (lower hn x) k t * y t) := by
  rw [← dual_cancel hn (layout hn (lower hn x) k) y]
  simp only [shear_layout,lower_realizes]

def zeroChild (K : Type u) [CommRing K] (second : Bool) (n : Nat) : OrdIn K second n :=
  ⟨fun _ _ _ => 0,fun _ _ _ _ => rfl⟩

theorem first_zero (hn : 0 < n) (z : Copy second n) (k : Fin (n+1)) :
    (firstDiag hn (zeroChild K second n)).val z k = 0 := by
  have h (t : Copy second n) (j : Fin (n+1)) :
      synthesis (zeroChild K second n).val t j = 0 := by
    simp [synthesis,zeroChild,BinarySplit.U,PolynomialSplit.sub_at,PolynomialSplit.shift]
    grind
  simp only [firstDiag,project,directions,read,atPivot,h]
  simp
  grind

theorem inverse_zero (hn : 0 < n) (x : OrdOut K second hn)
    (hz : ∀ z k, x.val z k = 0) : firstInv hn x = zeroChild K second n := by
  have e : x = firstDiag hn (zeroChild K second n) :=
    Subtype.ext (funext fun z => funext fun k => (hz z k).trans (first_zero hn z k).symm)
  rw [e,first_left]

theorem lower_allowed (hn : 0 < n) (x : Child K false n)
    (i : Digit false n) (k : Fin (n+1)) (child : Bool)
    (hx : child = true → x.1 = zeroChild K false n)
    (nz : entry hn (lower hn x) k i ≠ 0) :
    allowed false i.fst child := by
  obtain ⟨j,r⟩ := i
  cases j <;> cases child <;> simp [allowed]
  change (firstDiag hn x.1).val (ordinary hn r) k ≠ 0 at nz
  rw [hx rfl,first_zero] at nz
  exact False.elim (nz rfl)

theorem upper_allowed (hn : 0 < n) (x : Parent K true hn)
    (parent child : Bool) (f : OrdIn K true n → K) (g : QuotientRows K true n → K)
    (hx : parent = true → ∀ z k, x.1.val z k = 0)
    (hf : f (zeroChild K true n) = 0) (hg : child = false → ∀ y, g y = 0)
    (nz : inverseTranspose hn (fun t => f t.1 + g t.2) x ≠ 0) :
    allowed true parent child := by
  cases parent <;> cases child <;> simp [allowed]
  simp only [inverseTranspose,lowerInv,inverse_zero hn _ (hx rfl),hf,hg rfl] at nz
  grind

/-- With the class determined by an actual nonzero entry of the lower
    matrix, the routed output preserves the digit or raises its grade. -/
theorem first_move (hn : 0 < n) (d : Ready false n v) (z : Digit false n × Fin v)
    (x : Child K false n) (k : Fin (n+1)) (child : Bool)
    (c : Fin (returned false child n))
    (hx : child = true → x.1 = zeroChild K false n)
    (nz : entry hn (lower hn x) k (route hn d z).1 ≠ 0) :
    let out := emit hn d child (route hn d z).2 c
    out.1 = z.1 ∨ grade false out.1.fst = grade false z.1.fst + 1 :=
  Or.imp And.left id (route_grade hn d z child c (lower_allowed hn x (route hn d z).1 k child hx nz))

/-- The inverse-transposed matrix gives the same statement with the
    grades interchanged. -/
theorem second_move (hn : 0 < n) (d : Ready true n v) (z : Digit true n × Fin v)
    (x : Parent K true hn) (child : Bool) (c : Fin (returned true child n))
    (f : OrdIn K true n → K) (g : QuotientRows K true n → K)
    (hx : (route hn d z).1.fst = true → ∀ t k, x.1.val t k = 0)
    (hf : f (zeroChild K true n) = 0) (hg : child = false → ∀ y, g y = 0)
    (nz : inverseTranspose hn (fun t => f t.1 + g t.2) x ≠ 0) :
    let out := emit hn d child (route hn d z).2 c
    out.1 = z.1 ∨ grade true out.1.fst = grade true z.1.fst + 1 :=
  Or.imp And.left id (route_grade hn d z child c
    (upper_allowed hn x (route hn d z).1.fst child f g hx hf hg nz))

end ThinMatmul.ReaderSwap
