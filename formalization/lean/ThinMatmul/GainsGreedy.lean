import ThinMatmul.GainsMidpoint

/-!
Greedy discrepancy control for the two or three coordinates in E.1.
The quantity D−(v−z), where D is the running discrepancy in midpoint
weights, obeys a convex update toward the midpoint of the old and
new discrepancies. This gives direct finite bounds without a separate
summation by parts argument.
-/
namespace ThinMatmul.Gains
open Lean.Grind OrderedRing
universe v
variable {I : Type} [DecidableEq I]
variable {K : Type v} [Field K] [LE K] [LT K] [Std.IsLinearOrder K]
  [Std.LawfulOrderLT K] [OrderedRing K]
variable {t H : K} {axes : List I} {z d : I → K}

def bit (K : Type v) [Field K] (i j : I) : K := if i = j then 1 else 0

def mass (axes : List I) (d : I → K) := (axes.map d).sum

structure Law (axes : List I) (z : I → K) : Prop where
  two_three : axes.length = 2 ∨ axes.length = 3
  distinct : axes.Nodup
  all : ∀ i, i ∈ axes
  total : mass axes z = 1
  unit : ∀ j, 0 ≤ z j ∧ z j ≤ 1

def discrepancy (z d : I → K) (i : I) (t : K) (j : I) :=
  d j + W t*(bit K i j-z j)

def drift (z d v : K) := d-(v-z)

omit [LE K] [LT K] [Std.IsLinearOrder K] [Std.LawfulOrderLT K] [OrderedRing K] in
theorem mass_bit (l : List I) (hl : l.Nodup) (i : I) :
    mass l (bit K i) = if i ∈ l then 1 else 0 := by
  induction l with
  | nil => simp [mass]
  | cons j l ih =>
    obtain ⟨nj,nd⟩ := List.nodup_cons.mp hl
    change bit K i j + mass l (bit K i) = _
    rw [ih nd]
    by_cases e : i = j
    · simp [e, bit, nj, Semiring.add_zero]
    · simp only [bit, List.mem_cons, e, false_or]
      grind

omit [DecidableEq I] [LE K] [LT K] [Std.IsLinearOrder K] [Std.LawfulOrderLT K]
    [OrderedRing K] in
theorem mass_linear (l : List I) (d x y : I → K) (w : K) :
    mass l (fun j => d j + w*(x j-y j)) = mass l d + w*(mass l x - mass l y) := by
  induction l with
  | nil => simp [mass]; grind
  | cons a l ih =>
    simp only [mass, List.map_cons, List.sum_cons] at *
    rw [ih]
    grind

omit [LT K] [Std.IsLinearOrder K] [Std.LawfulOrderLT K] [OrderedRing K] in
theorem mass_discrepancy (law : Law axes z) (hd : mass axes d = 0) (i : I) (t : K) :
    mass axes (discrepancy z d i t) = 0 := by
  unfold discrepancy
  rw [mass_linear, mass_bit _ law.distinct, ite_eq_left (law.all i), law.total, hd]
  grind

omit [DecidableEq I] in
theorem cases_axes (h : axes.length = 2 ∨ axes.length = 3) :
    (∃ i j, axes = [i,j]) ∨ ∃ i j k, axes = [i,j,k] := by
  match axes with
  | [] => simp at h
  | [_] => simp at h
  | [i,j] => exact .inl ⟨i,j,rfl⟩
  | [i,j,k] => exact .inr ⟨i,j,k,rfl⟩
  | _::_::_::_::_ => simp at h

omit [DecidableEq I] in
theorem exists_low (law : Law axes z) (hd : mass axes d = 0) : ∃ i, d i ≤ 0 := by
  rcases cases_axes law.two_three with ⟨i,j,rfl⟩|⟨i,j,k,rfl⟩
  · simp only [mass, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil] at hd
    by_cases e : d i ≤ 0
    · exact ⟨i,e⟩
    · exact ⟨j,by grind⟩
  · simp only [mass, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil] at hd
    by_cases e : d i ≤ 0
    · exact ⟨i,e⟩
    by_cases f : d j ≤ 0
    · exact ⟨j,f⟩
    · exact ⟨k,by grind⟩

omit [DecidableEq I] in
theorem discrepancy_abs (law : Law axes z) (hd : mass axes d = 0) (hh : 0 ≤ H)
    (hi : ∀ j, d j ≤ 2*H) (j : I) : Within (4*H) (d j) := by
  have hj := law.all j
  unfold Within
  rcases cases_axes law.two_three with ⟨i,k,rfl⟩|⟨i,k,l,rfl⟩
  · simp only [mass, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil] at hd
    have := hi i
    have := hi k
    simp at hj
    grind
  · simp only [mass, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil] at hd
    have := hi i
    have := hi k
    have := hi l
    simp at hj
    grind

theorem bit_bounds (i j : I) : 0 ≤ bit K i j ∧ bit K i j ≤ 1 := by
  unfold bit
  split <;> grind

theorem discrepancy_upper (law : Law axes z) (ht : 0 < t) (ht' : 2*t ≤ 1) (hc : t ≤ H)
    (hd : ∀ j, d j ≤ 2*H) {i : I} (hi : d i ≤ 0) (j : I) :
    discrepancy z d i t j ≤ 2*H := by
  obtain ⟨_,hw,hw'⟩ := W_spec ht ht'
  obtain ⟨hz,_⟩ := law.unit j
  have h := hd j
  unfold discrepancy
  by_cases e : i = j
  · subst i
    have := mul_le_mul_of_nonneg_left (show bit K j j-z j ≤ 1 by
      have := bit_bounds (K:=K) j j
      grind) (show 0 ≤ W t by grind)
    grind
  · have := mul_le_mul_of_nonneg_left (show bit K i j-z j ≤ 0 by
      rw [bit,ite_eq_right e]
      grind) (show 0 ≤ W t by grind)
    grind

theorem drift_update (ht : 0 < t) (ht' : 2*t ≤ 1) (z d v i : K) :
    drift z (d+W t*(i-z)) (update t i v) =
      update t ((d+(d+W t*(i-z)))/2) (drift z d v) := by
  have e := (W_spec ht ht').1
  unfold drift update
  grind

theorem mid_bound (z d v d' v' : K)
    (hd : Within (4*H) d) (hd' : Within (4*H) d')
    (he : Within (4*H) (drift z d v)) (he' : Within (4*H) (drift z d' v')) :
    Within (8*H) ((v+v')/2-z) := by
  unfold drift Within at *
  grind

end ThinMatmul.Gains
