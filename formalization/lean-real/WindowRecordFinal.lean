import WindowRecordWidth
import LiveFinish

/-! Exact signed evaluation of all reader pages after selection.
The uniform polynomial charges the residue evaluator, coordinate
arithmetic on both ports, class comparisons, and the signed additions
on the actual route. Selection and external layout are separate. -/
set_option autoImplicit false
set_option cleanup.letToHave false
set_option maxHeartbeats 1900000
set_option maxRecDepth 6000
set_option exponentiation.threshold 16000
namespace ThinMatmul.IntegralAlgebra.Recover.Radix
open PackedBranch (Job Shapes Dots Plan Pooled Pools returned)
open PackedBranch.Parallel (Flow Method)
open LiveCap LiveCap.Inventory
open Modular
open Cascade.Compile (Poly)
attribute [local instance high] wired
variable {m n d s N : ℕ} {hm : 0 < m} {jobs : List Job} {F G : Shapes s}
    {V : Dots} {q : Plan s jobs F G} {z : Adaptive}

def limit (N : ℕ) := allowance N (unitFee N)
theorem limit_poly : Poly limit := allowance_poly unitFee_poly

def traced (N : ℕ) {j : Job} {z : Method (K hm) j} {x : K hm}
    (t : Charge.Ticket (Charge.work z) x) :=
  ∃ c, Charge.Ledger t.ops t.raw.val c ∧ c+t.ops*(16*(ordinal N)^2) ≤ t.ops * unitFee N

def CheckedRow (n N : ℕ) (r : Recipe hm) :=
  ∃ h : ExactMethod r.method, ∀ a,
    let w := r.widths a
    let t := Charge.make r.method h w
    Sizes N r.method w ∧
    legal n (digitBase N (visits N * unitFee N)) r.method h w ∧
    (∀ y x, traced N (z:=r.method) (t.1 y x)) ∧
    (∀ y x, traced N (z:=r.method) (t.2 y x))

theorem checked (hm : 0 < m) (u : Site n d s jobs V)
    (mark : Marked (Adaptive.cfg n z) u.chunk q) {x : Pools} (pos : 0 < n^50)
    (ok : Pooled jobs (n^50) V x) (room : 2^(n*d) ≤ N)
    (hd : n ≤ d) (sm : m ≤ 2^SmoothOrders.commonBits n)
    (size : ∀ j ∈ jobs, ClockPlan.Sized (2*2^n) j) :
    ∃ f : Flow (K hm) s (returned jobs (n^50) V) q u.kept,
      Inventory.select hm u.hn z q pos ok = some ⟨u.kept,u.fits,f⟩ ∧
      LiveChart.Realizes n d (Flow.Crop.mk u.kept u.fits f) ∧
      (∀ r ∈ sequences hm f, CheckedRow n N r) ∧
      ∃ fee, issue hm u.hn z q pos ok N (unitFee N) =
        some (rowsOf ((sequences hm f).map Recipe.emit),fee) ∧ fee ≤ limit N := by
  obtain ⟨f,hf,h,_⟩ := Inventory.exact_payload LiveChart.Front.crossing hm u mark pos ok room
  obtain ⟨fee,a,b,e⟩ := issue_billed hm u mark pos ok room hd sm size f h.1 hf (unitFee N)
  have hn := u.hn
  obtain ⟨dN,pp,_⟩ := digit_sizes hn hd room sm
  have nN : n ≤ N := hd.trans dN
  have tN : 2^n ≤ N :=
    (Nat.pow_le_pow_right (by decide : 0 < 2) (Nat.le_mul_of_pos_right _ (by omega : 0 < d))).trans room
  have cap : ∀ j ∈ jobs, VectorBranch.Routed.Room n (2^(1001*d)) j :=
    fun j hj => VectorBranch.Routed.job (by omega) hd le_rfl (size j hj)
  refine ⟨f,hf,h,?_,fee,a,b⟩
  intro r hr
  have w := size_inputs f h.1 r hr
  have fit := (recipes_fit f h.1 cap r hr).2
  have small := (size r.job w.1).2.trans (Nat.mul_le_mul_left 2 tN)
  have ex := exact_recipes u.hn z q pos ok ⟨u.kept,u.fits,f⟩ hf
  have p := (ex r hr).2.trans (Nat.pow_le_pow_left nN 2)
  obtain ⟨exact',legal⟩ := e r hr
  refine ⟨exact',fun i => ?_⟩
  have st := sizes (n:=n) r.method (r.widths i) p small
    ((w.2 i).trans (Nat.pow_le_pow_left nN 94)) ⟨(fit i).1,(fit i).2.trans pp⟩
  exact ⟨st,legal i,fun y x => ledger _ (hn.trans nN) p _,fun y x => ledger _ (hn.trans nN) p _⟩

theorem complete (hm : 0 < m) (u : Site n d s jobs V)
    (mark : Marked (Adaptive.cfg n z) u.chunk q) {x : Pools} (pos : 0 < n^50)
    (ok : Pooled jobs (n^50) V x) (room : 2^(n*d) ≤ N)
    (hd : n ≤ d) (sm : m ≤ 2^SmoothOrders.commonBits n)
    (size : ∀ j ∈ jobs, ClockPlan.Sized (2*2^n) j) :
    ∃ rows fee, issue hm u.hn z q pos ok N (unitFee N) = some (rows,fee) ∧
      (generate hm u.hn z q pos ok).map rowsOf = some rows ∧ fee ≤ limit N :=
  issue_exact LiveChart.Front.crossing hm u mark pos ok room hd sm size (unitFee N)

end ThinMatmul.IntegralAlgebra.Recover.Radix
