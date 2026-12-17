import StraightSourceDebitScales

/-! A joint guard for walking the raw networks and projecting the
coefficients of all of their scale gates, at the selected book entry. -/
set_option autoImplicit false
set_option maxRecDepth 5000
set_option exponentiation.threshold 4096
set_option maxHeartbeats 400000
namespace ThinMatmul.BudgetTransfer.Flat
open IntegralAlgebra IntegralPlain SmoothOrders ShortListScale
open GroupedRect.Combine GroupedCopies IntegralList
open Cascade.Compile (Poly)
variable {m n q d C t L N D u v a b r e I x y k : ℕ} {ρ : ℝ}
local instance : DecidableEq (Target I x y k).X :=
  inferInstanceAs (DecidableEq (GroupedRect.Combine.Block I x y))

namespace Scales
variable {F : ListForm (E m) (Target I x y k) r e}

def stream (n : ℕ) (G : Batch F u v) :=
  charges n G.first.gates + charges n G.right.gates + charges n G.decode.gates

theorem stream_le (G : Batch F u v) {left vec : ℕ}
    (ok : CoordinateBatchHeight.Heights (tower m).D G left vec vec)
    (dimle : Fourier.rank (orders m) ≤ a) (cb : commonBits n ≤ a)
    (hx : left ≤ b) (hy : vec ≤ b) :
    stream n G ≤ streamSize G * fee a b := by
  have first := charges_le _ ok.1 dimle cb hx
  have right := charges_le _ ok.2.1 dimle cb hy
  have out := charges_le _ ok.2.2 dimle cb hy
  refine (Nat.add_le_add (Nat.add_le_add first right) out).trans ?_
  rw [← add_mul,← add_mul]
  exact Nat.mul_le_mul_right _ (Nat.add_le_add (Nat.add_le_add (Nat.le_add_left ..)
    (Nat.le_add_left ..)) (Nat.le_add_left ..))

theorem scalar_bound (C : ℕ) (room : 2^q ≤ N) :
    ⌊factor (overhead C) q⌋₊ ≤ N^⌈overhead C⌉₊ := by
  have h : factor (overhead C) q ≤ ((N^⌈overhead C⌉₊:ℕ):ℝ) := by
    simpa using source_factor_bound C room
  exact (Nat.floor_mono h).trans_eq (Nat.floor_natCast _)

end Scales

namespace Entry
variable (e : Entry n) (h : e.Valid d C L ρ) (hn : 513 ≤ n) (hc : 2*(3*C+2+1) ≤ n)
    (p : WideList.Parameters n (Φ n) q t d) (arrays : q ≤ u*v) (j : choices n)

def projectCharge :=
  Scales.stream n (((e.generated h hn hc p j).2 u v arrays).1)

theorem project_safe :
    let G := ((e.generated h hn hc p j).2 u v arrays).1
    Scales.safe n G.first.gates ∧ Scales.safe n G.right.gates ∧ Scales.safe n G.decode.gates := by
  intro G
  have rank := (rank_bound (h.data j).hm).trans (e.modulus_le h hn p j)
  exact ⟨Scales.all rank _, Scales.all rank _, Scales.all rank _⟩

theorem project_le (sm : 2^q ≤ N) :
    e.projectCharge h hn hc p arrays j ≤ e.generatedSize h hn hc p arrays j *
      Scales.fee (N^3000) (N^⌈overhead C⌉₊) := by
  have lim : 2^(3000*q) ≤ N^3000 := by
    rw [mul_comm,pow_mul]
    exact Nat.pow_le_pow_left sm _
  have dm := (Aspect.Scale.room_cost hn p.many).2.2.1
  have cb := (common_limit (C:=C) hn p.many sm).2.1
  have hr := (rank_bound (h.data j).hm).trans ((e.modulus_le h hn p j).trans (dm.trans lim))
  have hx := Scales.scalar_bound C ((Nat.pow_le_pow_right (by decide) p.many).trans sm)
  have hy := Scales.scalar_bound C sm
  let G := (e.generated h hn hc p j).2 u v arrays
  exact Scales.stream_le G.1 G.2.1 hr cb hx hy

end Entry

def Book.projectCharge (b : Book n) (h : b.Valid C L ρ) (large : Φ n ≤ q) (arrays : q ≤ u*v) :=
  let i := select h.large q large
  ∑ j : choices n, (b.row i).projectCharge (h.rows i) h.large h.time (parameters h.large large) arrays j

noncomputable def projectCap (C D N : ℕ) :=
  sourceCap C D N + sourceCap C D N * Scales.fee (N^3000) (N^⌈overhead C⌉₊)

theorem projectCap_poly (C D : ℕ) : Poly (projectCap C D) := by
  have a := Poly.linear.power 3000
  have b := Poly.linear.power ⌈overhead C⌉₊
  have rate := (a.mul (a.mul ((Poly.constant 2).mul a))).mul
    ((((b.add (Poly.constant 1)).add a).add (Poly.constant 1)).power 2)
  exact (sourceCap_poly C D).add ((sourceCap_poly C D).mul rate)

theorem Book.charged (b : Book n) (h : b.Valid C L ρ) (large : Φ n ≤ q)
    (deg : Degree n L (catalogCost L C) (D*n)) (room : 2^(n*q) ≤ N)
    (hu : u ≤ N) (hv : v ≤ N) (arrays : q ≤ u*v) :
    b.sourceCount h large arrays + b.projectCharge h large arrays ≤ projectCap C D N := by
  let i := select h.large q large
  have p : WideList.Parameters n (Φ n) q (copies n q) i.val.val := parameters h.large large
  have sm := (guarded_power p room).1
  have count := b.source_size h large deg room hu hv arrays
  refine Nat.add_le_add count (le_trans ?_ (Nat.mul_le_mul_right _ count))
  unfold sourceCount
  rw [Finset.sum_mul]
  exact Finset.sum_le_sum fun j _ => (b.row i).project_le (h.rows i) h.large h.time p arrays j sm

end ThinMatmul.BudgetTransfer.Flat
