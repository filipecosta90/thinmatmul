import CurvePrefix

/-! A deterministic implementation of the balancing rule. A common
denominator D for the target law is fixed. After processing a suffix
of the dyadic list, the running discrepancy is represented in units of
1 / (D ∏ (2u−1)). No logarithms enter the comparison. -/
set_option autoImplicit false
namespace ThinMatmul.IntegerChoice
open ThinMatmul.Dyadic (Pair frac)
open RealScores (logarithm)
variable {I : Type} [DecidableEq I]

structure State (I : Type) where
  scale : ℕ
  num : I → ℤ
  pick : Pair → I

def first (default : I) (d : I → ℤ) : List I → I
  | [] => default
  | i::l => if d i ≤ 0 then i else first default d l

def width (q : Pair) := 2*q.u-1

def apply (axes : List I) (base : I) (D : ℕ) (w : I → ℕ) (q : Pair) (s : State I) :
    State I :=
  let i := first base s.num axes
  ⟨width q * s.scale,fun j =>
    (width q:ℤ) * s.num j + 2*s.scale * ((if i=j then (D:ℤ) else 0) - w j),
    fun p => if p=q then i else s.pick p⟩

def run (axes : List I) (base : I) (D : ℕ) (w : I → ℕ) : List Pair → State I
  | [] => ⟨1,fun _ => 0,fun _ => base⟩
  | q::ps => apply axes base D w q (run axes base D w ps)

variable {axes : List I} {base : I} {D : ℕ} {w : I → ℕ} {s : State I}
  {ps : List Pair} {q : Pair} {z : I → ℝ}

omit [DecidableEq I] in
theorem first_le (base : I) (d : I → ℤ) (h : ∃ i ∈ axes, d i ≤ 0) :
    d (first base d axes) ≤ 0 := by
  induction axes with
  | nil => simp at h
  | cons i l ih =>
    rw [first]
    split
    · assumption
    · apply ih
      obtain ⟨j,hj,le⟩ := h
      exact ⟨j,(List.mem_cons.mp hj).resolve_left (by rintro rfl; contradiction),le⟩

structure Law (axes : List I) (D : ℕ) (w : I → ℕ) (z : I → ℝ) : Prop where
  positive : 0 < D
  number : ∀ i, z i*D = w i
  law : Gains.Law axes z

noncomputable def ideal (z : I → ℝ) (f : Pair → I) (ps : List Pair) :=
  Gains.evaluate logarithm z (ps.map (fun q => (frac ℝ q,f q)))

def Good (axes : List I) (D : ℕ) (z : I → ℝ) (ps : List Pair) (s : State I) : Prop :=
  0 < s.scale ∧
  (∀ i, (s.num i:ℝ) = (ideal z s.pick ps).d i*D*s.scale) ∧
  ∀ l u, l++u=ps → Gains.Mesh (Dyadic.times ℝ u) ∧
    Gains.Invariant logarithm axes z (Dyadic.times ℝ u) (ideal z s.pick u)

theorem weight (h : q.Valid) : Gains.W (frac ℝ q) * width q = 2 := by
  have h₀ : (2:ℝ) ≤ q.u := by exact_mod_cast h.1
  have p : 0 < (q.u:ℝ) := by linarith
  have e : 0 < 1 - 1/(q.u:ℝ)/2 := by
    have : 1/(q.u:ℝ) ≤ 1 := (div_le_iff₀ p).mpr (by linarith)
    linarith
  rw [Gains.W,frac,width,Nat.cast_sub (by have := h.1; omega : 1 ≤ 2*q.u)]
  push_cast
  rw [div_mul_eq_mul_div,div_eq_iff e.ne']
  field_simp

theorem low (law : Law axes D w z) (a : Good axes D z ps s) (b : I) :
    (ideal z s.pick ps).d (first b s.num axes) ≤ 0 := by
  obtain ⟨i,v⟩ := Gains.exists_low law.law (a.2.2 [] ps rfl).2.zero
  have dp := law.positive
  have sp := a.1
  have e (j : I) : s.num j ≤ 0 ↔ (ideal z s.pick ps).d j ≤ 0 := by
    rw [← Int.cast_nonpos (R:=ℝ),a.2.1 j]
    constructor
    · intro h
      by_contra! k
      exact (not_lt_of_ge h) (by positivity)
    intro h
    exact mul_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonpos_of_nonneg h (by positivity))
      (by positivity)
  exact (e _).mp (first_le b s.num ⟨i,law.law.all i,(e _).mpr v⟩)

theorem numerator (law : Law axes D w z) (a : Good axes D z ps s) (b : I)
    (hq : q.Valid) (i : I) :
    ((apply axes b D w q s).num i:ℝ) =
      Gains.discrepancy z (ideal z s.pick ps).d (first b s.num axes) (frac ℝ q) i *
        D * (apply axes b D w q s).scale := by
  simp only [apply,Gains.discrepancy,Gains.bit]
  push_cast
  rw [a.2.1,← law.number]
  have eq := weight hq
  split <;>
    linarith only [congrArg (fun x => x * (s.scale:ℝ)*D) eq,
      congrArg (fun x => x * (s.scale:ℝ)*D*z i) eq]

theorem good (law : Law axes D w z) (b : I) (nd : ps.Nodup)
    (path : ∀ q ∈ ps, q.Valid) (mesh : Gains.Mesh (Dyadic.times ℝ ps)) :
    Good axes D z ps (run axes b D w ps) := by
  induction ps with
  | nil =>
    refine ⟨Nat.one_pos,fun i => by simp [run,ideal,Gains.evaluate,Gains.initial],?_⟩
    intro l u h
    obtain ⟨rfl,rfl⟩ := List.append_eq_nil_iff.mp h
    exact ⟨mesh,Gains.initial_invariant logarithm law.law⟩
  | cons q ps ih =>
    obtain ⟨ne,nd⟩ := List.nodup_cons.mp nd
    have v := path q List.mem_cons_self
    change Gains.Mesh (frac ℝ q :: Dyadic.times ℝ ps) at mesh
    have prev : Gains.Mesh (Dyadic.times ℝ ps) := by cases mesh; assumption
    let s := run axes b D w ps
    have a : Good axes D z ps s := ih nd (fun _ h => path _ (List.mem_cons_of_mem _ h)) prev
    let t := apply axes b D w q s
    have same (u : List Pair) (h : q ∉ u) : ideal z t.pick u = ideal z s.pick u := by
      unfold ideal
      congr 1
      apply List.map_congr_left
      intro p hp
      have : p ≠ q := by rintro rfl; contradiction
      simp [t,apply,this]
    have e : ideal z t.pick (q::ps) =
        Gains.next logarithm z (ideal z s.pick ps) (frac ℝ q) (first b s.num axes) := by
      change Gains.next logarithm z (ideal z t.pick ps) (frac ℝ q) (t.pick q) = _
      rw [same ps ne,show t.pick q = first b s.num axes by simp [t,apply]]
    change Good axes D z (q::ps) t
    refine ⟨Nat.mul_pos (by unfold width; have := v.1; omega) a.1,fun i => ?_,?_⟩
    · rw [e]; exact numerator law a b v i
    intro l u h
    cases l with
    | nil =>
      rw [List.nil_append] at h
      subst u
      refine ⟨mesh,?_⟩
      rw [e]
      cases mesh with
      | cons _ ht hx hf earlier =>
        exact Gains.advance_invariant logarithm law.law (a.2.2 [] ps rfl).2 ht hx hf earlier (low law a b)
    | cons p l =>
      have e := (List.cons.inj h).2
      rw [same u (by intro hq; exact ne (e ▸ List.mem_append_right l hq))]
      exact a.2.2 l u e

end ThinMatmul.IntegerChoice
