import GroupRefreshComparison

/-! Aligning the cell counts realizes the prescribed occupation window. -/
set_option autoImplicit false
set_option maxHeartbeats 1200000
noncomputable section
namespace ThinMatmul.Border.Refresh
open Real

theorem matched {k m n : ℕ} {Z : Fin 3 → ℝ} {B : List (List ℝ)} {L : List ℝ}
    {o : Fin 3} {w : Path} {s : List (Fin 3)} {l : List ℕ}
    (hz : Valid Z) (ht : Ready (B.flatten++L)) (time : spanTime (B.flatten++L)=n*log 2)
    (hk : 2≤k) (cap : 16*m≤k) (len : B.length=k*m) (tail : spanTime L≤3)
    (cells : ∀ t∈B, cell k t) (hw : w.length=(B.flatten++L).length)
    (hs : matchesCount Z m s) (sx : s.length=m) (hl : l∈boxes k s)
    (code : skim B w=encode s l) :
    onTime Z n (B.flatten++L) o w=1 := by
  obtain ⟨mass,e,f⟩ := clock_cost hk cap len
  have u := span_coarse cells
  have i := time_nonneg (ready_right ht)
  rw [time_add] at time
  have delta : |(m:ℝ)-n*log 2| ≤ 4 := by
    rw [abs_le]
    constructor <;> linarith only [u.1,u.2,time,i,tail,mass,e]
  obtain ⟨r,h⟩ := Finset.mem_filter.mp hl
  have pos := (row_iff.mp r).2.2
  have d := (decode (lengths hl) pos).1
  unfold onTime
  apply ite_eq_left
  intro j
  have p := occupation_coarse hk j o ht cells hw
  have v := visits_encode o j (lengths hl) pos
  rw [code,v,d,sx,h j] at p
  have kp : 0<(k:ℝ) := by exact_mod_cast (show 0<k by omega)
  have exactSize : ((k*s.count j:ℕ):ℝ)*unitTime k = s.count j := by
    rw [Nat.cast_mul,unitTime]
    field_simp
  rw [exactSize] at p
  have zle : Z j ≤ 1 :=
    (Finset.single_le_sum (f:=Z) (fun q _ => hz.1 q) (Finset.mem_univ j)).trans_eq hz.2
  have err : |((m:ℝ)-n*log 2)*Z j| ≤ 4 := by
    rw [abs_mul,abs_of_nonneg (hz.1 j)]
    exact (mul_le_of_le_one_right (abs_nonneg _) zle).trans delta
  rw [abs_le]
  constructor <;> linarith only [(abs_le.mp p).1,(abs_le.mp p).2,e,f,tail,
    (abs_le.mp (hs j)).1,(abs_le.mp (hs j)).2,(abs_le.mp err).1,(abs_le.mp err).2]

end ThinMatmul.Border.Refresh
