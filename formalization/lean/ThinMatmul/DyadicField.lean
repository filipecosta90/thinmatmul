import ThinMatmul.Dyadic

/-!
Dimension counts in the ordered field of the gain analysis.
The logarithms of consecutive ratios telescope exactly along a path.
-/
namespace ThinMatmul.Dyadic
open Lean.Grind OrderedRing Gains
universe v
scoped instance fieldCast {K : Type v} [Field K] : NatCast K := Semiring.natCast
variable {K : Type v} [Field K] [LE K] [LT K] [Std.IsLinearOrder K]
  [Std.LawfulOrderLT K] [OrderedRing K]
variable {a b n : Nat} {p : Pair} {l : List Pair}

theorem cast_le (h : a ≤ b) : (a:K) ≤ b := by
  obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le h
  have hk : (0:K) ≤ k := natCast_nonneg
  rw [Semiring.natCast_add]
  grind

theorem cast_lt (h : a < b) : (a:K) < b := by
  have e : ((a+1:Nat):K) ≤ b := cast_le h
  rw [Semiring.natCast_succ] at e
  grind

theorem cast_pos (h : 0 < a) : (0:K) < a := by
  have e := cast_lt (K:=K) h
  rwa [Semiring.natCast_zero] at e

theorem cast_le_iff : (a:K) ≤ b ↔ a ≤ b := by
  refine ⟨?_,cast_le⟩
  intro h
  by_cases e : b < a
  · have := cast_lt (K:=K) e
    grind
  · omega

omit [LE K] [LT K] [Std.IsLinearOrder K] [Std.LawfulOrderLT K] [OrderedRing K] in
theorem cast_sub (h : b ≤ a) : ((a-b:Nat):K) = (a:K)-b := by
  have he := congrArg (fun i : Nat => (i:K)) (Nat.sub_add_cancel h)
  simp only [Semiring.natCast_add] at he
  grind

theorem product_le {x y z w : K} (h : x ≤ y) (g : z ≤ w)
    (hz : 0 ≤ z) (hy : 0 ≤ y) : x*z ≤ y*w :=
  Std.le_trans (mul_le_mul_of_nonneg_right h hz) (mul_le_mul_of_nonneg_left g hy)

theorem log_mul (L : Log K) {x y : K} (hx : 0 < x) (hy : 0 < y) :
    L.ln (x*y) = L.ln x + L.ln y := by
  have e := L.quotient (x*y) y (mul_pos hx hy) hy
  rw [show x*y/y = x by grind] at e
  grind

theorem log_pow (L : Log K) {x : K} (hx : 0 < x) (n : Nat) :
    L.ln (x^n) = n * L.ln x := by
  have e (m : Nat) : 0 < x^m := by
    induction m with
    | zero => rw [Semiring.pow_zero]; grind
    | succ m ih => rw [Semiring.pow_succ]; exact mul_pos ih hx
  induction n with
  | zero => rw [Semiring.pow_zero,L.one,Semiring.natCast_zero,Semiring.zero_mul]
  | succ n ih =>
    rw [Semiring.pow_succ,log_mul L (e n) hx,ih, Semiring.natCast_succ]
    grind

def frac (K : Type v) [Field K] (p : Pair) : K := 1/(p.u:K)
def times (K : Type v) [Field K] (l : List Pair) := l.map (frac K)

theorem u_pos (hv : p.Valid) : (0:K) < p.u := cast_pos (Nat.lt_of_lt_of_le (by decide) hv.1)

theorem frac_spec (hv : p.Valid) :
    0 < frac K p ∧ 2*frac K p ≤ 1 ∧ frac K p * p.u = 1 := by
  have hu := u_pos (K:=K) hv
  have hd : frac K p * p.u = 1 := Field.div_mul_cancel (by grind)
  have h := cast_le (K:=K) hv.1
  rw [show ((2:Nat):K) = 2 by grind] at h
  refine ⟨div_pos (by grind) hu, cancel_le hu ?_, hd⟩
  rw [Semiring.mul_assoc,hd]
  grind

theorem fine (hv : p.Valid) : Fine (frac K p) := by
  apply fine_reciprocal p.u
  have e (m : Nat) : (List.replicate m (frac K p)).sum = (m:K)*frac K p := by
    induction m with
    | zero => rw [List.replicate_zero,List.sum_nil,Semiring.natCast_zero,Semiring.zero_mul]
    | succ m ih =>
      rw [List.replicate_succ,List.sum_cons,ih,Semiring.natCast_succ]
      grind
  rw [e,CommRing.mul_comm]
  exact (frac_spec hv).2.2

theorem earlier {q : Pair} (hp : p.Valid) (hq : q.Valid) (h : p.u ≤ 2*q.u) :
    frac K q ≤ 2*frac K p := by
  have he := cast_le (K:=K) h
  rw [Semiring.natCast_mul,show ((2:Nat):K) = 2 by grind] at he
  have eq := (frac_spec (K:=K) hq).2.2
  have ep := (frac_spec (K:=K) hp).2.2
  have pos := (frac_spec (K:=K) hq).1
  have e := mul_le_mul_of_nonneg_left he (show 0 ≤ frac K q by grind)
  apply cancel_le (u_pos hp)
  rw [Semiring.mul_assoc,ep]
  rw [show frac K q*(2*(q.u:K)) = 2 by grind] at e
  grind

theorem Path.valid (h : Path l a b) : ∀ p ∈ l, p.Valid := by
  induction h with
  | nil => simp
  | cons hv _ ih =>
    intro q hq
    rcases List.mem_cons.mp hq with rfl|m
    · exact hv
    · exact ih _ m

theorem mesh_of_path (h : Path l a b) (o : Ordered l) : Mesh (times K l) := by
  induction h with
  | nil => exact .nil
  | cons hv tail ih =>
    obtain ⟨h₁,h₂,_⟩ := frac_spec (K:=K) hv
    refine .cons (ih o.2) h₁ h₂ (fine hv) ?_
    intro t ht
    obtain ⟨q,hq,rfl⟩ := List.mem_map.mp ht
    exact earlier hv (tail.valid _ hq) (o.1 _ hq)

theorem mesh (l n : Nat) : Mesh (times K (schedule l n)) :=
  mesh_of_path (path l n) (ordered l n).1

theorem step_log (L : Log K) (hv : p.Valid) :
    step L (frac K p) = L.ln (p.before:K) - L.ln (p.after:K) := by
  have hu := hv.1
  have hh := hv.2
  have hbefore : 0 < p.before := Nat.mul_pos (by omega) hh
  have hafter : 0 < p.after := Nat.mul_pos (by omega) hh
  have ha := cast_pos (K:=K) hafter
  have hb := cast_pos (K:=K) hbefore
  have hq := (frac_spec (K:=K) hv).2.2
  have e : 1-frac K p = (p.after:K)/(p.before:K) := by
    have eq : (p.before:K) * (1-frac K p) = (p.after:K) := by
      rw [Pair.after,Pair.before,Semiring.natCast_mul,Semiring.natCast_mul,
        cast_sub (by omega), Semiring.natCast_one]
      grind
    grind
  rw [step,e,L.quotient _ _ ha hb]
  grind

theorem duration_path (L : Log K) (h : Path l a b) :
    duration L (times K l) = L.ln (b:K)-L.ln (a:K) := by
  induction h with
  | nil => simp only [duration,times,List.map_nil,List.sum_nil]; grind
  | cons hv _ ih =>
    simp only [duration,times,List.map_cons,List.sum_cons] at *
    rw [ih,step_log L hv]
    grind

theorem exact_duration (L : Log K) (l n : Nat) :
    duration L (times K (schedule l n)) = (n:K)*L.ln 2 := by
  rw [duration_path L (path l n),Semiring.natCast_one,L.one,Semiring.natCast_pow,
    show ((2:Nat):K) = 2 by grind,log_pow L (by grind)]
  grind

end ThinMatmul.Dyadic
