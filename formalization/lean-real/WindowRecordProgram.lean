import WindowRecordMixed

/-! Straight-line generation of signed local coordinates after branch
selection. The unit price U applies to the primitive address and signed
operations. Algebra operations are billed separately by Expr.total. -/
set_option autoImplicit false
set_option cleanup.letToHave false
set_option maxHeartbeats 2000000
set_option maxRecDepth 6000
namespace ThinMatmul.IntegralAlgebra.Recover.Radix
open PackedBranch (Job Shapes Dots Plan Pooled Pools returned)
open PackedBranch.Parallel (Flow)
open LiveCap LiveCap.Inventory
open Modular (exact_recipes)
open Cascade.Compile (Poly)
attribute [local instance high] wired
variable {m n d s H N D U : ℕ} {hm : 0 < m} {jobs : List Job} {F G : Shapes s}
    {V W : Dots} {q : Plan s jobs F G} {z : Adaptive}

def pages (n N U : ℕ) (rs : List (Recipe hm))
    (h : ∀ r ∈ rs, ExactMethod r.method) : Rows m × ℕ :=
  match rs with
  | [] => ([],1)
  | r::rs =>
    let a := active n N U r (h _ List.mem_cons_self)
    let b := pages n N U rs (fun z hz => h z (List.mem_cons_of_mem _ hz))
    (a.1::b.1,a.2+b.2+8)

theorem pages_ok (n N U : ℕ) (rs : List (Recipe hm))
    (h : ∀ r ∈ rs, ExactMethod r.method) (hn : 513 ≤ D)
    (sm : ∀ r ∈ rs, r.job.p+1 ≤ D^2) :
    let a := pages n N U rs h
    let b := denseTrace n N (fun _ _ _ _ _ => visits D * U) rs h
    a.1 = b.1 ∧ a.2 ≤ b.2 := by
  induction rs with
  | nil => exact ⟨rfl,le_rfl⟩
  | cons r rs ih =>
    have a := active_ok n N U r (h _ List.mem_cons_self) hn (sm _ List.mem_cons_self)
    have b := ih (fun r hr => h r (List.mem_cons_of_mem _ hr))
      (fun r hr => sm r (List.mem_cons_of_mem _ hr))
    exact ⟨congrArg₂ List.cons a.1 b.1,Nat.add_le_add_right (Nat.add_le_add a.2 b.2) 8⟩

def allowance (N U : ℕ) := digitFee N (visits N * U)

theorem allowance_poly {U : ℕ → ℕ} (u : Poly U) : Poly (fun i => allowance i (U i)) :=
  digitFee_poly (visits_poly.mul u)

private def withPages (hm : 0 < m) (n N U : ℕ)
    (rs : Option (List (Recipe hm)))
    (h : ∀ l, rs = some l → ∀ r ∈ l, ExactMethod r.method) : Option (Rows m × ℕ) :=
  match rs with
  | none => none
  | some l => some (pages n (digitBase N (visits N * U)) U l (h l rfl))

private theorem withPages_some (hm : 0 < m) (n N U : ℕ)
    (rs : Option (List (Recipe hm))) (h : ∀ l, rs = some l → ∀ r ∈ l, ExactMethod r.method)
    (l : List (Recipe hm)) (hit : rs = some l) :
    withPages hm n N U rs h = some (pages n (digitBase N (visits N * U)) U l (h l hit)) := by
  subst rs
  rfl

def issue (hm : 0 < m) (hn : 513 ≤ n) (z : Adaptive)
    (q : Plan s jobs F G) {x : Pools} (pos : 0 < H) (ok : Pooled jobs H V x)
    (N U : ℕ) : Option (Rows m × ℕ) :=
  withPages hm n N U (generateRecipes hm hn z q pos ok) (generateRecipes_exact hm hn z q pos ok)

theorem issue_billed (hm : 0 < m) (u : Site n d s jobs V)
    (mark : Marked (Adaptive.cfg n z) u.chunk q) {x : Pools} (pos : 0 < H)
    (ok : Pooled jobs H V x) (room : 2^(n*d) ≤ N)
    (hd : n ≤ d) (sm : m ≤ 2^SmoothOrders.commonBits n)
    (size : ∀ j ∈ jobs, ClockPlan.Sized (2*2^n) j)
    (f : Flow (K hm) s (returned jobs H V) q u.kept) (ready : VectorBranch.Routed.Ready n f)
    (hit : Inventory.select hm u.hn z q pos ok = some ⟨u.kept,u.fits,f⟩) (U : ℕ) :
    ∃ fee, issue hm u.hn z q pos ok N U =
        some (rowsOf ((sequences hm f).map Recipe.emit),fee) ∧
      fee ≤ allowance N U ∧
      ∀ r ∈ sequences hm f, ∃ h : ExactMethod r.method,
        ∀ a, legal n (digitBase N (visits N * U)) r.method h (r.widths a) := by
  have rr : generateRecipes hm u.hn z q pos ok = some (sequences hm f) := by
    rw [generateRecipes_eq, hit]
    rfl
  have nN := hd.trans (digit_sizes u.hn hd room sm).1
  have ex := exact_recipes u.hn z q pos ok ⟨u.kept,u.fits,f⟩ hit
  let rs := sequences hm f
  let h := generateRecipes_exact hm u.hn z q pos ok rs rr
  have cheaper := pages_ok n (digitBase N (visits N * U)) U rs h (u.hn.trans nN)
    fun r hr => (ex r hr).2.trans (Nat.pow_le_pow_left nN 2)
  obtain ⟨l,h₁,h₂,legal⟩ := selected_billed (T:=visits N * U) hm u mark pos ok room hd sm size f
    ready hit (fun _ _ _ _ _ => visits N * U) (fun _ _ _ _ _ _ => le_rfl)
  rw [selectedRows_some hm u.hn z q pos ok _ _ _ hit] at h₁
  have e := Prod.mk.inj (congrArg (fun c : Rows m × ℕ => (c.1,c.2)) (Option.some.inj h₁))
  refine ⟨_,?_,cheaper.2.trans (e.2.le.trans h₂),legal⟩
  rw [issue,withPages_some _ _ _ _ _ _ _ rr]
  exact congrArg some (Prod.ext (cheaper.1.trans e.1) rfl)

theorem issue_exact (cross : LiveChart.Front.Crossing) (hm : 0 < m) (u : Site n d s jobs V)
    (mark : Marked (Adaptive.cfg n z) u.chunk q) {x : Pools} (pos : 0 < n^50)
    (ok : Pooled jobs (n^50) V x) (room : 2^(n*d) ≤ N)
    (hd : n ≤ d) (sm : m ≤ 2^SmoothOrders.commonBits n)
    (size : ∀ j ∈ jobs, ClockPlan.Sized (2*2^n) j) (U : ℕ) :
    ∃ rows fee, issue hm u.hn z q pos ok N U = some (rows,fee) ∧
      (generate hm u.hn z q pos ok).map rowsOf = some rows ∧ fee ≤ allowance N U := by
  obtain ⟨f,hf,h,_⟩ := Inventory.exact_payload cross hm u mark pos ok room
  obtain ⟨fee,eq,bill,_⟩ := issue_billed hm u mark pos ok room hd sm size f h.1 hf U
  refine ⟨_,fee,eq,?_,bill⟩
  rw [generate_eq,hf]
  rfl

end ThinMatmul.IntegralAlgebra.Recover.Radix
