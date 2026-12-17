import ThinMatmul.PackedDigitCopies

/-!
The square test in companion Lemma D.1. For j terms bounded by M on the
x,y and proposal coordinates, the signed sums fit an interval of
length 8jM²+1 on each leg. All comparisons are over integer indices.
-/
namespace ThinMatmul.PackedDigit.Square
structure Term where
  x : Int
  y : Int
  z : Int
  h : Int

def Valid (M : Nat) (a : Term) :=
  a.z = a.x+a.y ∧ 0 ≤ a.x ∧ a.x ≤ M ∧ 0 ≤ a.y ∧ a.y ≤ M ∧ 0 ≤ a.h ∧ a.h ≤ M

def xLeg (a : Term) := a.x^2
def yLeg (a : Term) := a.h^2 + 2*a.h*a.y
def zLeg (a : Term) := -2*a.h*a.z

def labels (l : List Term) : Triple :=
  ((l.map xLeg).sum, (l.map yLeg).sum, (l.map zLeg).sum)

def cost (l : List Term) :=
  (l.map xLeg).sum + (l.map yLeg).sum + (l.map zLeg).sum

def span (j M : Nat) := j * (4 * M^2)
def test (r : Triple) : Bool := decide (r.1+r.2.1+r.2.2 = 0)
def schedule (j M : Nat) :=
  copies (-(span j M:Int)) (2*span j M+1) test

variable {M : Nat} {a : Term}

theorem square_identity (hz : a.z = a.x+a.y) :
    xLeg a + yLeg a + zLeg a = (a.x-a.h)^2 := by
  rw [xLeg, yLeg, zLeg, hz]
  grind

theorem single_bounds (ha : Valid M a) :
    0 ≤ xLeg a ∧ xLeg a ≤ 4*(M:Int)^2 ∧
    0 ≤ yLeg a ∧ yLeg a ≤ 4*(M:Int)^2 ∧
    -(4*(M:Int)^2) ≤ zLeg a ∧ zLeg a ≤ 0 := by
  obtain ⟨hz,hx,hx',hy,hy',hh,hh'⟩ := ha
  have hm : 0 ≤ (M:Int) := by omega
  have hM := Int.mul_nonneg hm hm
  have h1 := Int.mul_le_mul hx' hx' hx hm
  have h2 := Int.mul_le_mul hh' hh' hh hm
  have h3 := Int.mul_le_mul hh' hy' hy hm
  have h4 := Int.mul_le_mul hh' hx' hx hm
  have h5 := Int.mul_nonneg hx hx
  have h6 := Int.mul_nonneg hh hh
  have h7 := Int.mul_nonneg hh hy
  have h8 := Int.mul_nonneg hh hx
  rw [xLeg, yLeg, zLeg, hz, show (M:Int)^2 = (M:Int)*M by grind,
    show a.x^2 = a.x*a.x by grind, show a.h^2 = a.h*a.h by grind,
    Int.mul_assoc, Int.mul_assoc (-2) a.h, Int.mul_add a.h]
  omega

theorem leg_sum_bounds (l : List Term) (hl : ∀ t ∈ l, Valid M t) (f : Term → Int)
    (hf : ∀ t, Valid M t → -(4*(M:Int)^2) ≤ f t ∧ f t ≤ 4*(M:Int)^2) :
    -(span l.length M:Int) ≤ (l.map f).sum ∧
    (l.map f).sum < -(span l.length M:Int) + ↑(2*span l.length M+1) := by
  induction l with
  | nil => simp [span]
  | cons t l ih =>
    have h := hf t (hl t (by simp))
    have h' := ih (fun a ha => hl a (by simp [ha]))
    simp only [span, List.length_cons, List.map_cons, List.sum_cons, Int.natCast_add,
      Int.natCast_mul, Int.natCast_pow, Int.natCast_one, Int.add_mul, Int.one_mul] at *
    omega

theorem cost_characterization (l : List Term) (hl : ∀ t ∈ l, Valid M t) :
    0 ≤ cost l ∧ (cost l = 0 ↔ ∀ a ∈ l, a.x = a.h) := by
  induction l with
  | nil => simp [cost]
  | cons a l ih =>
    have ha := hl a (by simp)
    obtain ⟨hn,hi⟩ := ih (fun i h => hl i (by simp [h]))
    have hc : cost (a::l) = (a.x-a.h)^2 + cost l := by
      rw [← square_identity ha.1]
      simp only [cost, List.map_cons, List.sum_cons]
      omega
    rw [hc]
    by_cases h : a.x = a.h
    · simpa [h] using And.intro hn hi
    · have pos : 0 < (a.x-a.h)^2 := by
        by_cases lt : a.h < a.x
        · exact Int.pow_pos (by omega)
        · rw [show (a.x-a.h)^2 = (a.h-a.x)^2 by grind]
          exact Int.pow_pos (by omega)
      exact ⟨by omega, fun e => by omega, fun f => (h (f a (by simp))).elim⟩

theorem count_test (l : List Term) (hl : ∀ t ∈ l, Valid M t) :
    (schedule l.length M).count (labels l) =
      if l.all (fun a => decide (a.x = a.h)) then 1 else 0 := by
  have hm : 0 ≤ (M:Int)^2 := Int.pow_nonneg (by omega)
  have hx := leg_sum_bounds l hl xLeg (fun t ht => by have := single_bounds ht; omega)
  have hy := leg_sum_bounds l hl yLeg (fun t ht => by have := single_bounds ht; omega)
  have hz := leg_sum_bounds l hl zLeg (fun t ht => by have := single_bounds ht; omega)
  have eq : test (labels l) = l.all (fun a => decide (a.x = a.h)) := by
    apply Bool.eq_iff_iff.mpr
    simp only [test, List.all_eq_true, decide_eq_true_eq]
    exact (cost_characterization l hl).2
  rw [← eq]
  exact copies_count test hx hy hz

/-- Square test with an explicit copy bound, exact multiplicity and
the equality of the two returned dot coordinates on every survivor. -/
theorem square_test (j M : Nat) :
    (schedule j M).length ≤ (8*j*M^2+1)^3 ∧
    ∀ l : List Term, l.length = j → (∀ a ∈ l, Valid M a) →
      (schedule j M).count (labels l) = (if l.all (fun a => decide (a.x = a.h)) then 1 else 0) ∧
      ((schedule j M).count (labels l) = 1 → ∀ a ∈ l, a.z-a.h = a.y) := by
  constructor
  · rw [show 8*j*M^2 = 2*span j M by unfold span; grind]
    exact copies_length _ _ _
  · intro l hj hl
    subst j
    refine ⟨count_test l hl, ?_⟩
    rw [count_test l hl]
    intro he a ha
    split at he
    · rename_i heq
      have := of_decide_eq_true (List.all_eq_true.mp heq a ha)
      have := (hl a ha).1
      omega
    · contradiction

end ThinMatmul.PackedDigit.Square
