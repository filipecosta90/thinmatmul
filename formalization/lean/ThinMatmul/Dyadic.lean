import ThinMatmul.GainsBalance

/-!
Integer schedule of the paired moves in Appendix B and the finite formula companion.
Lists, as for Gains.Mesh, start at the last (smallest) step.
A record (u,h) means L=u h before the pair and L-h after it.
-/
namespace ThinMatmul.Dyadic

structure Pair where
  u : Nat
  h : Nat
  deriving DecidableEq, Repr

def Pair.before (p : Pair) := p.u*p.h
def Pair.after (p : Pair) := (p.u-1)*p.h
def Pair.Valid (p : Pair) := 2 ≤ p.u ∧ 0 < p.h

def band : Nat → Nat → Nat → List Pair
  | _, _, 0 => []
  | m, h, k+1 => ⟨m+1,h⟩ :: band (m+1) h k

def visits (b l : Nat) := 2^(min b l)
def stride (b l : Nat) := 2^(b-min b l)

def schedule (l : Nat) : Nat → List Pair
  | 0 => []
  | b+1 => schedule l b ++ band (visits b l) (stride b l) (visits b l)

/-- The shift divides both totals. Multiplicities are 2u-1 and 2u-2. -/
theorem Pair.moves {p : Pair} (hv : p.Valid) :
    p.before = p.after+p.h ∧ (2*p.u-1+1)*p.h = 2*p.before ∧
    (2*p.u-2+1)*p.h+p.h = 2*p.before ∧
    2 ≤ 2*p.u-1 ∧ 2 ≤ 2*p.u-2 := by
  obtain ⟨h,_⟩ := hv
  unfold before after
  rw [← Nat.succ_mul, Nat.succ_eq_add_one, Nat.sub_add_cancel (show 1 ≤ p.u by omega),
    Nat.sub_add_cancel (show 1 ≤ 2*p.u by omega), ← Nat.succ_mul, Nat.succ_eq_add_one,
    show 2*p.u-2+1+1 = 2*p.u by omega, Nat.mul_assoc]
  omega

inductive Path : List Pair → Nat → Nat → Prop
  | nil (L : Nat) : Path [] L L
  | cons {p : Pair} {l : List Pair} {M : Nat} (valid : p.Valid)
      (tail : Path l p.before M) : Path (p::l) p.after M

theorem Path.append {l r : List Pair} {a b c : Nat} (hl : Path l a b) (hr : Path r b c) :
    Path (l++r) a c := by
  induction hl with
  | nil => exact hr
  | cons hv _ ih => exact .cons hv (ih hr)

theorem Path.total_shift {l : List Pair} {a b : Nat} (hl : Path l a b) :
    (l.map Pair.h).sum + a = b := by
  induction hl with
  | nil => simp
  | cons hv _ ih => rw [List.map_cons,List.sum_cons]; have := (Pair.moves hv).1; omega

theorem band_path {m h : Nat} (hm : 0 < m) (hh : 0 < h) (k : Nat) :
    Path (band m h k) (m*h) ((m+k)*h) := by
  induction k generalizing m with
  | zero => exact .nil _
  | succ k ih =>
    rw [band, show m+(k+1) = m+1+k by omega]
    exact .cons (p:=⟨m+1,h⟩) ⟨by simp; omega,hh⟩ (ih (by omega))

theorem visits_pos (b l : Nat) : 0 < visits b l := Nat.pow_pos (by decide)
theorem stride_pos (b l : Nat) : 0 < stride b l := Nat.pow_pos (by decide)

theorem stride_spec (b l : Nat) :
    visits b l * stride b l = 2^b ∧ stride b l = max 1 (2^b / 2^l) := by
  have prod : visits b l * stride b l = 2^b := by
    rw [visits,stride,← Nat.pow_add, Nat.add_sub_of_le (Nat.min_le_left b l)]
  refine ⟨prod,?_⟩
  by_cases h : l ≤ b
  · rw [← prod, visits, Nat.min_eq_right h, Nat.mul_div_cancel_left _ (Nat.pow_pos (by decide))]
    have := stride_pos b l
    omega
  · have e : 2^b < 2^l := Nat.pow_lt_pow_right (by decide) (by omega)
    simp [stride,Nat.min_eq_left (show b ≤ l by omega),Nat.div_eq_of_lt e]

theorem path (l n : Nat) : Path (schedule l n) 1 (2^n) := by
  induction n with
  | zero => exact .nil _
  | succ b ih =>
    have h := band_path (visits_pos b l) (stride_pos b l) (visits b l)
    rw [Nat.add_mul,(stride_spec b l).1, ← Nat.mul_two, ← Nat.pow_succ] at h
    exact ih.append h

theorem band_length (m h k : Nat) : (band m h k).length = k := by
  induction k generalizing m <;> simp_all [band]

theorem steps (l n : Nat) : (schedule l n).length ≤ n * 2^l := by
  induction n with
  | zero => simp [schedule]
  | succ b ih =>
    rw [schedule,List.length_append,band_length,Nat.succ_mul]
    exact Nat.add_le_add ih (Nat.pow_le_pow_right (by decide) (Nat.min_le_right _ _))

theorem band_range {m h k : Nat} {p : Pair} (hp : p ∈ band m h k) :
    m < p.u ∧ p.u ≤ m+k ∧ p.h = h := by
  induction k generalizing m with
  | zero => simp [band] at hp
  | succ k ih =>
    rw [band] at hp
    rcases List.mem_cons.mp hp with rfl|hp
    · simp
    · have := ih hp
      omega

/-- Every earlier step has inverse denominator at most twice that
of the current one, expressed without division as u ≤ 2u_earlier. -/
def Ordered : List Pair → Prop
  | [] => True
  | p::l => (∀ q ∈ l, p.u ≤ 2*q.u) ∧ Ordered l

theorem ordered_append {l r : List Pair} (hl : Ordered l) (hr : Ordered r)
    (sep : ∀ p ∈ l, ∀ q ∈ r, p.u ≤ 2*q.u) : Ordered (l++r) := by
  induction l with
  | nil => exact hr
  | cons p l ih =>
    obtain ⟨h,hl⟩ := hl
    refine ⟨?_, ih hl (fun q hq => sep q (by simp [hq]))⟩
    intro q hq
    rcases List.mem_append.mp hq with a|a
    · exact h q a
    · exact sep p (by simp) q a

theorem ordered_band (m h k : Nat) : Ordered (band m h k) := by
  induction k generalizing m with
  | zero => trivial
  | succ k ih =>
    refine ⟨?_,ih _⟩
    intro q hq
    change m+1 ≤ 2*q.u
    have := band_range hq
    omega

theorem visits_mono (b l : Nat) : visits b l ≤ visits (b+1) l :=
  Nat.pow_le_pow_right (by decide) (by omega)

theorem ordered (l n : Nat) : Ordered (schedule l n) ∧
    ∀ p ∈ schedule l n, p.u ≤ 2*visits n l := by
  induction n with
  | zero => exact ⟨trivial,by simp [schedule]⟩
  | succ b ih =>
    rw [schedule]
    constructor
    · apply ordered_append ih.1 (ordered_band _ _ _)
      intro p hp q hq
      have := ih.2 p hp
      have := band_range hq
      omega
    · intro p hp
      have := visits_mono b l
      rcases List.mem_append.mp hp with h|h
      · have := ih.2 p h
        omega
      · have := band_range h
        omega

/-- For n≥2 this is ceil(log₂(n)/2), computed without real logs. -/
def level (n : Nat) := ((n-1).log2 + 2) / 2

theorem level_bounds {n : Nat} (hn : 2 ≤ n) :
    n ≤ (2^level n)^2 ∧ (2^level n)^2 < 4*n := by
  have low := Nat.log2_self_le (show n-1 ≠ 0 by omega)
  have high := Nat.lt_log2_self (n:=n-1)
  have e := Nat.pow_le_pow_right (n:=2) (by decide)
    (show (n-1).log2 + 1 ≤ level n * 2 by unfold level; omega)
  have f := Nat.pow_le_pow_right (n:=2) (by decide)
    (show level n * 2 ≤ (n-1).log2 + 2 by unfold level; omega)
  rw [Nat.pow_add] at f
  rw [← Nat.pow_mul]
  omega

end ThinMatmul.Dyadic
