import IntegerChoicePrincipal
import CurveItinerary

/-! Connect the integer selector to the actual asymmetric schedule.
Both the chronological list of batch parameters and the individual
borrowed dimensions are determined by integer computations. -/
set_option autoImplicit false
namespace ThinMatmul.IntegerChoice
open MultiState (Leg rootX)
open Population (ell r)
open SingleRun (loan)
open Shape (gain)
open Aspect (Size)
open Aspect.Scale
open Aspect.Splits (Plays Stable Aligneds)
open ShortListScale (Φ scale)
noncomputable section
variable {n d C a b c : ℕ}

def scripts (a b c n d : ℕ) : Plays n d :=
  let w := script a b c n
  ⟨⟨w⟩,⟨w⟩,⟨w⟩⟩

def Price (a b c n d : ℕ) (t : Loan) :=
  ∀ i, t.take (Aspect.Splits.idx i) = 2^(account n d t.size (areaSum a b c) (opposite a b c) i)

theorem prices {s : ℕ} {T : Aspect.Splits.Table s n} {ts : List Loan}
    (ha : 0 < a) (hb : 0 < b) (hc : 0 < c)
    (h : Aligneds T d (Shape.z a b c) ts) :
    ∀ t ∈ ts, Price a b c n d t := by
  unfold Aligneds at h
  generalize (SingleRun.mesh n).reverse = l at h
  induction h with
  | nil => simp
  | cons x _ ih =>
    obtain ⟨_,jobs,_,_,rfl⟩ := x
    intro t ht
    rcases List.mem_cons.mp ht with rfl|tail
    · exact fun i => principal ha hb hc n d s i
    exact ih t tail

theorem curved_route (hk : 150001 ≤ C) :
    ∃ N : ℕ, 513 ≤ N ∧ ∀ s : Size, Curved s → ∀ n ≥ N, ∀ d, Data C s.x n d →
      (∀ i, 1/(18*√(n:ℝ)) ≤ gain s.a s.b s.c i) →
      ∀ a b c : ℕ, 0 < a → 0 < b → 0 < c →
      Shape.z s.a s.b s.c = Shape.z a b c →
      ∃ u : Itinerary s C (C+150000) n d,
        Loan.trace u.ts = (scripts a b c n d).lists ∧ (∀ t ∈ u.ts, Price a b c n d t) ∧
        ∀ l v, l++v = Aspect.Splits.pairs n → ∀ i,
          ((run Aspect.Splits.axes .x (areaSum a b c) (opposite a b c) v).num i).natAbs ≤
            2*areaSum a b c*2^(3*d) := by
  obtain ⟨N,h⟩ := SingleRun.eventual_loan 1 300000
  refine ⟨max 513 N,le_max_left ..,?_⟩
  intro s curve n hn d data bound x y₀ z₀ hx hy hz eqz
  have tiny : (4*loan 300000 n)^3 ≤ n^2 := by simpa only [one_mul] using h n (by omega)
  have hn' : 257 ≤ n := by omega
  have hd : n*r n*ell n ≤ d := by
    rw [Nat.mul_assoc]
    exact data.many
  have hu := data.cap (by omega) (by exact_mod_cast (by omega : 1 ≤ C))
  have nd : n ≤ d := (Nat.le_mul_of_pos_right _ (Population.mesh_size hn').1).trans
    ((Nat.le_mul_of_pos_right _ (Population.ell_pos _)).trans hd)
  have hb := curve.pos.trans_le s.cb
  have ha := hb.trans_le s.ba
  let z := Shape.z s.a s.b s.c
  have law : Gains.Law Aspect.Splits.axes z := Shape.z_law ha hb curve.pos
  let w := script x y₀ z₀ n
  have bal : Aspect.Splits.Balanced z w (Aspect.Splits.pairs n) := by
    rw [show z = Shape.z x y₀ z₀ from eqz]
    exact curved hx hy hz (by omega)
  obtain ⟨y,r',size,origin⟩ := Aspect.Splits.initial w n
  let a : Plays n d := ⟨⟨w⟩,⟨w⟩,⟨w⟩⟩
  have ok (m : ℕ) : Stable z (⟨w⟩ : Aspect.Splits.Table m n) := ⟨law,bal,bound⟩
  obtain ⟨ts,us,vs,G,al,bl,cl,eq,live,jobs,⟨route⟩⟩ :=
    Aspect.Splits.route a hn' hd nd (ok _) (ok _) (ok _) (origin _) (origin _) (origin _)
  obtain ⟨ints,moves,_,len⟩ := a.three_counts hn' hd hu
  have funds (i : Leg) :
      0 < Loan.roll n (capital C d) (ts++us++vs) (index i) ∧
      |Real.logb 2 (Loan.roll n (capital C d) (ts++us++vs) (index i):ℝ) -
        2*n*d*gain s.a s.b s.c i| ≤ ((C+150000:ℕ):ℝ)*d := by
    rw [show 2*(n:ℝ)*d*gain s.a s.b s.c i = 2*gain s.a s.b s.c i*n*d by ring]
    push_cast
    exact Aspect.Splits.funds hn' hu hd hk tiny a (ok _) (ok _) (ok _) al bl cl i
      (Shape.gain_lt_one ha hb curve.pos i).le
  have ready : ∀ t ∈ ts++us++vs, Price x y₀ z₀ n d t := by
    rw [show z = Shape.z x y₀ z₀ from eqz] at al bl cl
    intro t ht
    rcases List.mem_append.mp ht with left|h₃
    · rcases List.mem_append.mp left with h₁|h₂
      · exact prices hx hy hz al t h₁
      exact prices hx hy hz bl t h₂
    exact prices hx hy hz cl t h₃
  refine ⟨⟨ts++us++vs,fun _ => rootX y r',G,route,?_,?_,live,?_,?_,?_,?_,?_,jobs,?_,?_,?_⟩,
    eq,ready,fun _ _ e => curved_bits hx hy hz (by omega) hd e⟩
  · intro i
    simp [GroupSize.Exact,rootX]
    omega
  · intro i
    simp only [MultiState.Shape.need,rootX]
    omega
  · rw [eq]
    exact fun _ h => a.group_size hn' hd hu h
  · rw [eq]
    exact fun _ h => (a.each hn' hd hu h).1
  · rw [eq]; exact moves
  · rw [eq]; exact ints
  · rw [eq]; exact len
  · rw [eq]; exact issued a hk hn' hd hu
  · intro i
    obtain ⟨pos,b⟩ := funds i
    apply (Real.le_logb_iff_rpow_le (by norm_num : (1:ℝ)<2) (by exact_mod_cast pos)).mp
    linarith only [(abs_le.mp b).1]
  · intro i
    obtain ⟨pos,b⟩ := funds i
    apply (Real.logb_le_iff_le_rpow (by norm_num : (1:ℝ)<2) (by exact_mod_cast pos)).mp
    linarith only [(abs_le.mp b).2]

end
end ThinMatmul.IntegerChoice
