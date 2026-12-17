import CurveCorrect

/-! Choose one three-leg schedule with simultaneous estimates at every
cut. Subtracting two cuts bounds the exchanges in one physical loan. -/
set_option autoImplicit false
namespace ThinMatmul.Aspect.Splits
open MultiState (Leg)
open Shape (rotate)
open ThinMatmul.Dyadic (Pair frac)
open RealScores (logarithm)
open Population (r)
noncomputable section
variable {z : Leg → ℝ} {w : Choice} {ps : List Pair} {n : ℕ}

def axes : List Leg := [.x,.y,.z]
def times (ps : List Pair) := Dyadic.times ℝ ps
def duration (ps : List Pair) := Gains.duration logarithm (times ps)
def cubes (ps : List Pair) := Gains.cubes (times ps)
def rate (z : Leg → ℝ) (j : Leg) := 4*z (rotate j)*z (rotate (rotate j))
def pairs (n : ℕ) := Dyadic.schedule (Dyadic.level n) n

def Balanced (z : Leg → ℝ) (w : Choice) (ps : List Pair) :=
  ∀ l u : List Pair, l++u=ps → Gains.Mesh (times u) ∧
    Gains.Invariant logarithm axes z (times u) (ideal z w u)

theorem balanced (law : Gains.Law axes z) (nd : ps.Nodup) (mesh : Gains.Mesh (times ps)) :
    ∃ w, Balanced z w ps := by
  induction ps with
  | nil =>
    refine ⟨fun _ => .x,?_⟩
    intro l u h
    obtain ⟨rfl,rfl⟩ := List.append_eq_nil_iff.mp h
    exact ⟨.nil,Gains.initial_invariant logarithm law⟩
  | cons q ps ih =>
    obtain ⟨ne,nd⟩ := List.nodup_cons.mp nd
    have prev : Gains.Mesh (times ps) := by
      change Gains.Mesh (frac ℝ q :: times ps) at mesh
      cases mesh; assumption
    obtain ⟨w,ok⟩ := ih nd prev
    have inv := (ok [] ps rfl).2
    obtain ⟨i,low⟩ := Gains.exists_low law inv.zero
    let v : Choice := fun p => if p=q then i else w p
    have same (u : List Pair) (h : q ∉ u) : ideal z v u = ideal z w u := by
      unfold ideal
      congr 1
      apply List.map_congr_left
      intro p hp
      have : p ≠ q := by rintro rfl; contradiction
      simp [v,this]
    refine ⟨v,?_⟩
    intro l u e
    cases l with
    | nil =>
      rw [List.nil_append] at e
      subst u
      refine ⟨mesh,?_⟩
      rw [ideal_step,same ps ne,show v q = i by simp [v]]
      change Gains.Mesh (frac ℝ q :: times ps) at mesh
      cases mesh with
      | cons _ ht hx hf earlier => exact Gains.advance_invariant logarithm law inv ht hx hf earlier low
    | cons p l =>
      have h := (List.cons.inj e).2
      have b := ok l u h
      refine ⟨b.1,?_⟩
      rw [same u (by intro hq; exact ne (h ▸ List.mem_append_right l hq))]
      exact b.2

theorem choose (law : Gains.Law axes z) (hn : 2 ≤ n) : ∃ w, Balanced z w (pairs n) := by
  have nd := RunClock.no_repeat (Dyadic.level n) 0 n
  rw [SharpGains.itinerary_eq,List.nodup_reverse] at nd
  exact balanced law nd (Dyadic.totals logarithm hn).2.1

theorem cubes_nonneg (ps : List Pair) : 0 ≤ cubes ps := by
  induction ps with
  | nil => exact le_rfl
  | cons q ps ih => exact add_nonneg (by unfold frac; positivity : 0 ≤ frac ℝ q ^ 3) ih

theorem score_bound (law : Gains.Law axes z) (hn : 2 ≤ n) (h : Balanced z w (pairs n))
    (s : ℕ) (j : Leg) (l u : List Pair) (eq : l++u=pairs n) :
    |2*score w s j u - s*rate z j*duration u| ≤ 6214*s + 4*n*r n := by
  obtain ⟨path,_,length,_,_,cube⟩ := Dyadic.totals logarithm hn
  change (pairs n).length ≤ n*r n at length
  change cubes (pairs n) ≤ 3 at cube
  have add : cubes (l++u) = cubes l + cubes u := by simp [cubes,times,Gains.cubes,Dyadic.times]
  rw [← eq,add] at cube
  have small : cubes u ≤ 3 := by linarith only [cube,cubes_nonneg l]
  rw [← eq,List.length_append] at length
  have len : (u.length:ℝ) ≤ n*(r n:ℝ) := by exact_mod_cast (show u.length ≤ n*r n by omega)
  have valid : ∀ q ∈ u, q.Valid :=
    fun q e => path.valid _ (show q ∈ pairs n by rw [←eq]; exact List.mem_append_right l e)
  obtain ⟨mesh,inv⟩ := h l u eq
  have ctl := inv.control _ (by norm_num : (0:ℝ) ≤ 1/2) (Gains.mesh_half mesh)
  have ne : rotate j ≠ rotate (rotate j) := by cases j <;> decide
  have a := (inv.mixed _ _ ne).add (Gains.potential_bound law inv.unit ctl (rotate j) (rotate (rotate j)))
  unfold Gains.residual at a
  rw [sub_add_cancel] at a
  have b : |(ideal z w u).b (rotate j) (rotate (rotate j))
      - 2*z (rotate j)*z (rotate (rotate j))*duration u| ≤ 3106 := by
    exact abs_le.mpr (a.mono (by change 1032*cubes u+10 ≤ 3106; linarith))
  have c := mul_le_mul_of_nonneg_left b (Nat.cast_nonneg (α:=ℝ) s)
  rw [← abs_of_nonneg (Nat.cast_nonneg (α:=ℝ) s),← abs_mul,
    abs_of_nonneg (Nat.cast_nonneg (α:=ℝ) s)] at c
  have hi := weighted law w s valid j
  have d := abs_le.mp (le_sub_iff_add_le.mpr hi)
  have dp : 0 ≤ due s u := (abs_nonneg _).trans (estimate law w s valid j)
  rw [rate,abs_le]
  constructor <;> linarith only [(abs_le.mp c).1,(abs_le.mp c).2,d.1,d.2,len,dp]

end
end ThinMatmul.Aspect.Splits
