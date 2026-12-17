import ThinMatmul.PackedDigitDistance

/-!
An explicit test for packed digits. The held leg reads the integer x
and the public scale T. Each other leg reads its own integer, the
agreed proposal h and, for the y leg, the known higher prefix k.
All three divisions are Euclidean, including the negative z term.
-/
namespace ThinMatmul.PackedDigit

/-- A term at one tested position with true common prefix k.
The two readers agree on h. Lower digits may still be unknown. -/
structure Digit where
  k : Int
  v : Int
  suffix : List Int
  h : Int
  y : Int

def Valid (B : Int) (a : Digit) :=
  Allowed B a.v ∧ Allowed B a.h ∧ ∀ d ∈ a.suffix, Allowed B d

def scale (B : Int) (a : Digit) := B^a.suffix.length
def packed (B : Int) (a : Digit) := (B*a.k+a.v)*scale B a + value B a.suffix

def held (B T x : Int) : Int :=
  let k := x / T / B
  let v := (x / T) % B
  B^2 * ((2*x+1 - (2*B*k+1)*T)*v - v^2*T)

def readerY (B T y k h : Int) := B^2 * ((h^2+h*(2*B*k+1))*T + 2*h*y)
def readerZ (B z h : Int) := -(B^2) * h * (2*z+1)

def xLeg (B : Int) (a : Digit) := held B (scale B a) (packed B a) / scale B a
def yLeg (B : Int) (a : Digit) := readerY B (scale B a) a.y a.k a.h / scale B a
def zLeg (B : Int) (a : Digit) := readerZ B (packed B a + a.y) a.h / scale B a

def rounded (B : Int) (a : Digit) := xLeg B a + yLeg B a + zLeg B a

variable {B : Int} {a : Digit}

theorem scale_pos (hb : 2 ≤ B) (a : Digit) : 0 < scale B a :=
  Int.pow_pos (by omega)

/-- Recover the digit and prefix on the held leg from x alone. -/
theorem recover (hb : 2 ≤ B) (ha : Valid B a) :
    packed B a / scale B a / B = a.k ∧ (packed B a / scale B a) % B = a.v := by
  have h := suffix_bounds hb a.suffix ha.2.2
  have eq : packed B a / scale B a = B*a.k+a.v := by
    refine ((Int.ediv_emod_unique (r:=value B a.suffix) (scale_pos hb a)).mpr ⟨?_,h⟩).1
    rw [packed, Int.mul_comm, Int.add_comm]
  rw [eq]
  obtain ⟨hv,hv'⟩ := ha.1
  exact (Int.ediv_emod_unique (by omega)).mpr ⟨Int.add_comm _ _, by omega, by omega⟩

theorem expanded (hb : 2 ≤ B) (ha : Valid B a) :
    held B (scale B a) (packed B a) + readerY B (scale B a) a.y a.k a.h +
      readerZ B (packed B a + a.y) a.h =
    distance B (scale B a) (a.v-a.h) (error B a.suffix) := by
  obtain ⟨hk,hv⟩ := recover hb ha
  simp only [held, hk, hv]
  simp only [readerY, readerZ, distance, error, packed, scale]
  grind

theorem floor_three (x y z T : Int) (ht : 0 < T) :
    T*(x/T+y/T+z/T) ≤ x+y+z ∧ x+y+z < T*(x/T+y/T+z/T+3) := by
  have h (a : Int) : T*(a/T) ≤ a ∧ a < T*(a/T)+T := by
    have := Int.emod_add_mul_ediv a T
    have := Int.emod_lt_of_pos a ht
    have := Int.emod_nonneg a (show T ≠ 0 by omega)
    omega
  have hx := h x
  have hy := h y
  have hz := h z
  simp only [Int.mul_add]
  omega

/-- Pointwise floor loss is less than three. A mismatch has unrounded
scaled distance at least 2B, while a match has distance exactly zero. -/
theorem rounded_bounds (hb : 2 ≤ B) (ha : Valid B a) :
    (a.v = a.h ∧ -3 < rounded B a ∧ rounded B a ≤ 0) ∨
    (a.v ≠ a.h ∧ 2*B-3 < rounded B a ∧ rounded B a ≤ B^4) := by
  have ht := scale_pos hb a
  have f := floor_three (held B (scale B a) (packed B a))
    (readerY B (scale B a) a.y a.k a.h) (readerZ B (packed B a + a.y) a.h) _ ht
  rw [expanded hb ha] at f
  change scale B a * rounded B a ≤ _ ∧ _ < scale B a * (rounded B a + 3) at f
  by_cases e : a.v = a.h
  · left
    simp only [e, Int.sub_self, distance, Int.zero_mul, Int.mul_zero] at f
    have h := Int.lt_of_mul_lt_mul_left
      (show scale B a * 0 < scale B a * (rounded B a + 3) by simpa using f.2) (by omega)
    have h' := Int.le_of_mul_le_mul_left
      (show scale B a * rounded B a ≤ scale B a * 0 by simpa using f.1) ht
    exact ⟨e,by omega,h'⟩
  · right
    obtain ⟨hv,hv'⟩ := ha.1
    obtain ⟨hh,hh'⟩ := ha.2.1
    have d := distance_bounds (d:=a.v-a.h) hb ht (by omega) (by omega)
      (error_bounds hb a.suffix ha.2.2)
    have h := Int.lt_of_mul_lt_mul_left (Int.lt_of_le_of_lt d.1 f.2) (by omega)
    exact ⟨e,by omega,Int.le_of_mul_le_mul_left (Int.le_trans f.1 d.2) ht⟩

def total (B : Int) (l : List Digit) :=
  (l.map (xLeg B)).sum + (l.map (yLeg B)).sum + (l.map (zLeg B)).sum

theorem total_bounds (hb : 2 ≤ B) (l : List Digit) (hl : ∀ a ∈ l, Valid B a) :
    ((∀ a ∈ l, a.v = a.h) ∧ -3*(l.length:Int) ≤ total B l ∧ total B l ≤ 0) ∨
    ((∃ a ∈ l, a.v ≠ a.h) ∧ 2*B-3*(l.length:Int) ≤ total B l ∧
      total B l ≤ (l.length:Int)*B^4) := by
  induction l with
  | nil => simp [total]
  | cons a l ih =>
    have r := rounded_bounds hb (hl a (by simp))
    have s := ih (fun i hi => hl _ (by simp [hi]))
    have ht : total B (a::l) = rounded B a + total B l := by
      simp only [total, rounded, List.map_cons, List.sum_cons]
      omega
    have hB : 0 ≤ B^4 := Int.pow_nonneg (by omega)
    have hm : 0 ≤ (l.length:Int)*B^4 := Int.mul_nonneg (by omega) hB
    rw [ht, List.length_cons, Int.natCast_add, Int.natCast_one, Int.add_mul, Int.one_mul]
    rcases r with ⟨e,lo,hi⟩|⟨e,lo,hi⟩ <;> rcases s with ⟨f,lo',hi'⟩|⟨f,lo',hi'⟩
    · exact .inl ⟨by simpa [e] using f,by omega,by omega⟩
    · obtain ⟨d,hd,ne⟩ := f
      exact .inr ⟨⟨d,by simp [hd],ne⟩,by omega,by omega⟩
    · exact .inr ⟨⟨a,by simp,e⟩,by omega,by omega⟩
    · exact .inr ⟨⟨a,by simp,e⟩,by omega,by omega⟩

end ThinMatmul.PackedDigit
