import ThinMatmul.FourierRoot
import ThinMatmul.SpareTensor

/-!
# Prime-power Fourier transforms, Appendix I

Over any commutative ring the explicit Fourier matrix squares to
the length times coordinate reversal. A unit length then gives the
inverse and an invertible linear factor for the spare-copy construction.
-/

namespace ThinMatmul.Fourier
open Lean.Grind ThinMatmul.Panel ThinMatmul.SpareCopies
attribute [local instance] Semiring.natCast
universe u
variable {K : Type u} [CommRing K] {p a b q : Nat} {ζ : K}

def Principal (q : Nat) (ζ : K) :=
  ∀ k : Nat, geom (ζ ^ k) q = if q ∣ k then (q : K) else 0

theorem Root.principal {z : K} (h : Root p a z) (le : b ≤ a) :
    Principal (p^b) (z ^ (p^a/p^b)) := h.orthogonal le

def J (i : Fin q) : Fin q :=
  ⟨if i.val = 0 then 0 else q - i.val, by split <;> omega⟩

@[simp] theorem J_J (i : Fin q) : J (J i) = i := by
  apply Fin.ext
  simp only [J]
  split <;> split <;> omega

theorem reverse_iff (i j : Fin q) : q ∣ i.val + j.val ↔ J i = j := by
  constructor
  · rintro ⟨m,h⟩
    have ml : m < 2 := by
      apply Nat.lt_of_mul_lt_mul_left (a := q)
      rw [← h]
      omega
    have : m = 0 ∨ m = 1 := by omega
    simp only [J,Fin.ext_iff]
    rcases this with rfl|rfl <;> simp only [Nat.mul_zero,Nat.mul_one] at h <;> split <;> omega
  · rintro rfl
    simp only [J]
    split
    · exact ⟨0,by omega⟩
    · exact ⟨1,by omega⟩

def entry (ζ : K) (i j : Fin q) := ζ ^ (i.val * j.val)

def F (ζ : K) (x : Fin q → K) (i : Fin q) :=
  total (List.finRange q) (fun j => entry ζ i j * x j)

theorem linear (ζ : K) : Linear (F (q := q) ζ) := by
  constructor
  · intro x y; funext i
    simp only [F,plus,Semiring.left_distrib,total_add]
  · intro c x; funext i
    unfold F scale
    rw [through_total _ _ (fun z => c*z) (Semiring.left_distrib c)]
    apply total_congr
    intro j _
    grind

theorem square_entry (h : Principal q ζ) (i j : Fin q) :
    total (List.finRange q) (fun k => entry ζ i k * entry ζ k j) =
    if J i = j then (q : K) else 0 := by
  simp only [← reverse_iff]
  refine Eq.trans ?_ (h (i.val + j.val))
  unfold geom
  rw [← total_fin]
  apply total_congr
  intro k _
  rw [entry,entry,← Semiring.pow_add,← pow_mul]
  exact congrArg (ζ ^ ·) (by grind)

theorem square (h : Principal q ζ) (x : Fin q → K) (i : Fin q) :
    F ζ (F ζ x) i = (q : K) * x (J i) := by
  have step (k : Fin q) := through_total (List.finRange q) (fun j => entry ζ k j * x j)
    (fun y => entry ζ i k * y) (Semiring.left_distrib _)
  simp only [F,step]
  rw [exchange _ _ (fun k j => entry ζ i k * (entry ζ k j * x j))]
  refine Eq.trans ?_ ((total_delta _ (List.nodup_finRange _) (J i) ((q : K) * x (J i))).trans
    (ite_eq_left (List.mem_finRange _)))
  apply total_congr
  intro j _
  simp only [← Semiring.mul_assoc]
  rw [← through_total _ (fun k => entry ζ i k * entry ζ k j)
    (fun y => y*x j) (fun a b => Semiring.right_distrib a b _),square_entry h]
  split
  · rename_i e
    rw [e]
  · exact Semiring.zero_mul _

def inverse (ζ c : K) (x : Fin q → K) (i : Fin q) := c * F ζ x (J i)

theorem inverse_linear (ζ c : K) : Linear (inverse (q := q) ζ c) := by
  constructor
  · intro x y; funext i
    simp only [inverse,(linear ζ).add,plus,Semiring.left_distrib]
  · intro s x; funext i
    simp only [inverse,(linear ζ).mul,scale]
    grind

theorem inverse_left (h : Principal q ζ) (c : K) (unit : c * (q : K) = 1)
    (x : Fin q → K) : inverse ζ c (F ζ x) = x := by
  funext i
  rw [inverse,square h,J_J,← Semiring.mul_assoc,unit,Semiring.one_mul]

theorem inverse_right (h : Principal q ζ) (c : K) (unit : c * (q : K) = 1)
    (x : Fin q → K) : F ζ (inverse ζ c x) = x := by
  let y := F ζ (fun i => c * x (J i))
  have e : F ζ y = x := by
    funext i
    unfold y
    rw [square h,J_J]
    grind
  exact (congrArg (F ζ ∘ inverse ζ c) e.symm).trans
    ((congrArg (F ζ) (inverse_left h c unit y)).trans e)

def iso (h : Principal q ζ) (c : K) (unit : c * (q : K) = 1) : Iso K (Fin q) where
  f := F ζ
  g := inverse ζ c
  lf := linear _
  lg := inverse_linear _ _
  fg := inverse_right h c unit
  gf := inverse_left h c unit

def factor (h : Principal q ζ) (c : K) (unit : c * (q : K) = 1) : Factor K :=
  ⟨Fin q,Schedule.fin q,iso h c unit⟩

theorem unit_divisor {L : Nat} (d : q ∣ L) (c : K) (unit : c * (L : K) = 1) :
    (c * (↑(L/q) : K)) * (q : K) = 1 := by
  rw [Semiring.mul_assoc,← Semiring.natCast_mul,Nat.div_mul_cancel d,unit]

/-- One transform supplied by a maximal prime power dividing the common order. -/
def Root.factor {z : K} (h : Root p a z) (le : b ≤ a) {L : Nat} (d : p^a ∣ L)
    (c : K) (unit : c * (L : K) = 1) : Factor K :=
  Fourier.factor (h.principal le) _
    (unit_divisor (Nat.dvd_trans (Nat.pow_dvd_pow p le) d) c unit)

end ThinMatmul.Fourier
