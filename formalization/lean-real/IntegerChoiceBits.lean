import IntegerChoice

/-! Storage and intermediate arithmetic bounds throughout the run.
A suffix of the stored list is a chronological stage. -/
set_option autoImplicit false
namespace ThinMatmul.IntegerChoice
open ThinMatmul.Dyadic (Pair)
open Aspect.Splits (pairs)
open Population (ell r)
open RealScores (logarithm)
variable {I : Type} [DecidableEq I]
variable {axes : List I} {base : I} {D n d : ℕ} {w : I → ℕ} {s : State I}
  {ps : List Pair} {q : Pair} {z : I → ℝ}

theorem small (h : Good axes D z ps s) (i : I) : (s.num i).natAbs ≤ 2*D*s.scale := by
  obtain ⟨mesh,inv⟩ := h.2.2 [] ps rfl
  have a := (inv.control _ (by norm_num : (0:ℝ) ≤ 1/2) (Gains.mesh_half mesh)).abs i
  have b : |(ideal z s.pick ps).d i| ≤ 2 :=
    abs_le.mpr (by constructor <;> linarith only [a.1,a.2])
  apply (Nat.cast_le (α:=ℝ)).mp
  have na (x : ℤ) : (x.natAbs:ℝ) = |(x:ℝ)| := by
    rw [← Int.cast_abs, ← Int.natCast_natAbs, Int.cast_natCast]
  rw [na,h.2.1,abs_mul,abs_mul,abs_of_nonneg (Nat.cast_nonneg (α:=ℝ) D),
    abs_of_nonneg (Nat.cast_nonneg (α:=ℝ) s.scale)]
  push_cast
  exact mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right b (by positivity)) (by positivity)

omit [DecidableEq I] in
theorem Law.weight (h : Law axes D w z) (i : I) : w i ≤ D := by
  apply (Nat.cast_le (α:=ℝ)).mp
  rw [←h.number]
  exact mul_le_of_le_one_left (Nat.cast_nonneg _) (h.law.unit i).2

theorem width_bound (mem : q ∈ pairs n) : width q ≤ 2^(3*ell n) := by
  have a := (Dyadic.ordered (Dyadic.level n) n).2 q mem
  have b : Dyadic.visits n (Dyadic.level n) ≤ r n :=
    Nat.pow_le_pow_right (by decide) (Nat.min_le_right _ _)
  refine le_trans (show width q ≤ 2*(2*r n) by unfold width; omega) ?_
  unfold r
  rw [← pow_succ',← pow_succ']
  apply Nat.pow_le_pow_right (by decide)
  have := (Population.level_ell n).1
  have := Population.ell_pos n
  omega

theorem scale_size (b : I) (sub : ∀ q ∈ ps, q ∈ pairs n) :
    (run axes b D w ps).scale ≤ 2^(ps.length*(3*ell n)) := by
  induction ps with
  | nil => simp [run]
  | cons q l ih =>
    rw [List.length_cons, Nat.succ_mul,pow_add,mul_comm]
    exact Nat.mul_le_mul (width_bound (sub q List.mem_cons_self))
      (ih (fun _ h => sub _ (List.mem_cons_of_mem q h)))

theorem unique (n : ℕ) : (pairs n).Nodup := by
  have eq := RunClock.no_repeat (Dyadic.level n) 0 n
  rw [SharpGains.itinerary_eq,List.nodup_reverse] at eq
  exact eq

theorem whole (law : Law axes D w z) (b : I) (hn : 2 ≤ n) :
    Good axes D z (pairs n) (run axes b D w (pairs n)) := by
  obtain ⟨path,mesh,_⟩ := Dyadic.totals logarithm hn
  exact good law b (unique n) path.valid mesh

theorem stage (law : Law axes D w z) (b : I) (hn : 2 ≤ n) (hd : n*r n*ell n ≤ d)
    {l u} (e : l++u = pairs n) :
    let s := run axes b D w u
    s.scale ≤ 2^(3*d) ∧ ∀ i, (s.num i).natAbs ≤ 2*D*s.scale := by
  intro s
  obtain ⟨path,_,len,_⟩ := Dyadic.totals logarithm hn
  have sub : ∀ q ∈ u, q ∈ pairs n :=
    fun q h => by rw [←e]; exact List.mem_append_right _ h
  have nd := unique n
  rw [←e,List.nodup_append] at nd
  have g := good law b nd.2.1 (fun q h => path.valid q (sub q h)) ((whole law b hn).2.2 l u e).1
  refine ⟨(scale_size b sub).trans ?_,small g⟩
  change (pairs n).length ≤ n*r n at len
  rw [←e,List.length_append] at len
  apply Nat.pow_le_pow_right (by decide)
  rw [show u.length*(3*ell n) = 3*(u.length*ell n) by ac_rfl]
  exact Nat.mul_le_mul_left _ ((Nat.mul_le_mul_right _ (by omega : u.length ≤ n*r n)).trans hd)

theorem products (law : Law axes D w z) (b : I) (hn : 2 ≤ n) (hd : n*r n*ell n ≤ d)
    {l u} (e : l++q::u = pairs n) (i : I) :
    let s := run axes b D w u
    let j := first b s.num axes
    ((width q:ℤ)*s.num i).natAbs ≤ 2*D*2^(3*d) ∧
    (2*(s.scale:ℤ)*((if j=i then (D:ℤ) else 0)-w i)).natAbs ≤ 2*D*2^(3*d) := by
  intro s j
  obtain ⟨a,h⟩ := stage law b hn hd (l:=l++[q]) (u:=u) (by simpa)
  have x : width q * s.scale ≤ 2^(3*d) := (stage law b hn hd e).1
  have wsmall : ((if j=i then (D:ℤ) else 0)-w i).natAbs ≤ D := by
    have := law.weight i
    split <;> omega
  simp only [Int.natAbs_mul,Int.natAbs_natCast]
  constructor
  · apply (Nat.mul_le_mul_left _ (h i)).trans
    change width q * (2 * D * s.scale) ≤ _
    rw [Nat.mul_left_comm]
    exact Nat.mul_le_mul_left _ x
  · rw [Nat.mul_assoc,Nat.mul_comm s.scale,← Nat.mul_assoc]
    exact Nat.mul_le_mul (Nat.mul_le_mul_left _ wsmall) a

end ThinMatmul.IntegerChoice
