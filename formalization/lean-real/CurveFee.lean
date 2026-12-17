import CurvePay
import CurveRoute

/-! Fees charged to each group include the rounded input quotient,
the column padding, the per-split crops and both modal errors. -/
set_option autoImplicit false
namespace ThinMatmul.Aspect.Splits
open PackedBranch (Dots)
open ThinMatmul.Dyadic (Pair)
open MultiState (Leg)
open Scale (Loan)
open SingleRun (mesh)
open Population (ell r)
open Real (log)
noncomputable section
variable {n d s : ℕ} {T : Table s n} {z : Leg → ℝ} {bands : List ℕ}
  {t : Loan} {V : Dots} {ts : List Loan} {ls : List (List ℕ)}

def fee (T : Table s n) (b : List ℕ) :=
  2*((T.group b).length:ℝ) + RunLoans.columnBits n (T.group b) +
    (16*s*cubes (Table.part n b) + 82*ell n*(Table.part n b).length) + 1

def fees (T : Table s n) (ls : List (List ℕ)) := (ls.map (fee T)).sum

theorem fee_pos (T : Table s n) (b : List ℕ) : 0 ≤ fee T b := by
  have := cubes_nonneg (Table.part n b)
  unfold fee
  positivity

theorem fees_pos (T : Table s n) (ls : List (List ℕ)) : 0 ≤ fees T ls :=
  List.sum_nonneg (fun _ h => by obtain ⟨b,_,rfl⟩ := List.mem_map.mp h; exact fee_pos T b)

theorem due_pos (T : Table s n) (u : List Pair) (i : Leg) : 0 ≤ T.due i u := by
  unfold Table.due
  apply List.sum_nonneg
  intro x h
  obtain ⟨q,_,rfl⟩ := List.mem_map.mp h
  unfold Table.charge Dyadic.frac
  positivity

theorem pay_once (hn : 257 ≤ n) (hu : d ≤ n^5) (hs : s ≤ 2*d) (i : Leg)
    (a : Aligned T d z bands t) (room : principal n d s z (idx i) ≤ V (idx i)) :
    0 < Loan.pay n V t (idx i) ∧
    |log (Loan.pay n V t (idx i):ℝ) - log (V (idx i):ℝ) -
      2*T.due i (Table.part n bands)| ≤ fee T bands := by
  obtain ⟨hb,jobs,map,h,rfl⟩ := a
  let L := principal n d s z
  let t : Loan := ⟨s,singles jobs,L⟩
  have p : 0 < L (idx i) := Nat.two_pow_pos _
  have e := line_eq T map
  have ad : SingleRun.admissible n (jobs.map PackedBranch.Job.batch) := by
    rw [e]
    exact (T.each hn hu hs (List.mem_map.mpr ⟨bands,List.mem_reverse.mpr hb,rfl⟩)).1
  obtain ⟨u,v,g⟩ := interval hn hb
  have good : ∀ q ∈ Table.part n bands, q.Valid := fun q h =>
    pair_valid n q (by rw [←g]; exact List.mem_append_left _ (List.mem_append_right _ h))
  have r := group_error T i good (by omega)
  obtain ⟨positive,cost⟩ := back hn h (idx i) p ad s
  have len : jobs.length = (T.group bands).length := by rw [← e,List.length_map]
  rw [map,e,len] at cost
  let receipt : RunLoans.Receipt :=
    ⟨_,positive,2*T.due i (Table.part n bands),
      mul_nonneg (by norm_num) (due_pos T _ _)⟩
  obtain ⟨pos,bound⟩ := RunLoans.step_log receipt p room
  refine ⟨pos,bound.trans ?_⟩
  change |log (Loan.back n t (idx i):ℝ) - log (L (idx i):ℝ) -
    2*T.due i (Table.part n bands)| + log 2 ≤ _
  change |log (Loan.back n t (idx i):ℝ) - log (L (idx i):ℝ) - _| ≤ _ at cost
  rw [fee,← le_sub_iff_add_le,abs_le]
  constructor <;> linarith only [one_log,abs_le.mp cost,abs_le.mp r]

def returns (T : Table s n) (ls : List (List ℕ)) (i : Leg) :=
  ((ls.map (fun b => 2*T.due i (Table.part n b))).sum)

theorem pay_many (hn : 257 ≤ n) (hu : d ≤ n^5) (hs : s ≤ 2*d) (i : Leg)
    (a : List.Forall₂ (Aligned T d z) ls ts) (hp : 0 < V (idx i))
    (room : log (principal n d s z (idx i):ℝ) + fees T ls ≤ log (V (idx i):ℝ)) :
    0 < Loan.roll n V ts (idx i) ∧
    |log (Loan.roll n V ts (idx i):ℝ) - log (V (idx i):ℝ) - returns T ls i| ≤ fees T ls := by
  induction a generalizing V with
  | nil => simp [Loan.roll,hp,returns,fees]
  | @cons b t ls ts h _ ih =>
    have f := fee_pos T b
    have rest := fees_pos T ls
    have nn := due_pos T (Table.part n b) i
    rw [show fees T (b::ls) = fee T b + fees T ls by rfl] at room ⊢
    have avail := RunLoans.log_room (show 0 < principal n d s z (idx i) from Nat.two_pow_pos _)
      hp (by linarith only [room,f,rest])
    obtain ⟨p,h1⟩ := pay_once hn hu hs i h avail
    obtain ⟨q,h2⟩ := ih p (by linarith only [room,nn,(abs_le.mp h1).1])
    refine ⟨q,?_⟩
    rw [Loan.roll,show returns T (b::ls) i = 2*T.due i (Table.part n b)+returns T ls i by rfl,abs_le]
    constructor <;> linarith only [abs_le.mp h1,abs_le.mp h2]

end
end ThinMatmul.Aspect.Splits
