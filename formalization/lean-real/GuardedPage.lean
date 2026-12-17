import GuardedReady

/-! Keep only the base depths usable under the power guard.
Depths are addressed by an offset, without filtering a list of size n^5. -/
set_option autoImplicit false
set_option maxHeartbeats 1100000
set_option maxRecDepth 5000
namespace ThinMatmul.BudgetTransfer.Flat
open ShortListScale ScanCost
variable {n N q C L : ℕ} {ρ : ℝ}

def capDepth (n N : ℕ) := min (n^5) ((8*N).log2 / n)
def pageCount (n N : ℕ) := capDepth n N + 1 - Φ n
abbrev PageIndex (n N : ℕ) := Fin (pageCount n N)
def depth (i : PageIndex n N) := Φ n + i.val

theorem few_pages (n N : ℕ) : pageCount n N ≤ (8*N).log2 + 1 := by
  unfold pageCount capDepth
  have := Nat.div_le_self (8*N).log2 n
  omega

theorem depth_le (i : PageIndex n N) : depth i ≤ capDepth n N := by
  have e := i.isLt
  unfold pageCount at e
  unfold depth
  omega

def depthIndex (i : PageIndex n N) : DepthIndex n :=
  ⟨⟨depth i, Nat.lt_succ_of_le ((depth_le i).trans (min_le_left _ _))⟩,Nat.le_add_right _ _⟩

theorem depth_size (hn : 0 < n) (i : PageIndex n N) : n * depth i ≤ (8*N).log2 := by
  rw [Nat.mul_comm]
  exact (Nat.le_div_iff_mul_le hn).mp ((depth_le i).trans (min_le_right _ _))

theorem selected_le (hn : 513 ≤ n) (hq : Φ n ≤ q) : (Book.select hn q hq).val.val ≤ q := by
  have ht := (parameters hn hq).positive.2.1
  exact (cutoff_le_iff ht).mpr (Nat.le_mul_of_pos_right _ ht)

def selected (hn : 513 ≤ n) (q : ℕ) (hq : Φ n ≤ q)
    (budget : n*q ≤ (8*N).log2) : PageIndex n N := by
  let r := Book.select hn q hq
  have le : q ≤ (8*N).log2 / n :=
    (Nat.le_div_iff_mul_le (by omega)).mpr (Nat.mul_comm _ _ ▸ budget)
  have top : r.val.val ≤ capDepth n N :=
    le_min (Nat.le_of_lt_succ r.val.isLt) ((selected_le hn hq).trans le)
  have low : Φ n ≤ r.val.val := r.property
  exact ⟨r.val.val - Φ n, by unfold pageCount;omega⟩

theorem depth_selected (hn : 513 ≤ n) (hq : Φ n ≤ q) (budget : n*q ≤ (8*N).log2) :
    depth (selected hn q hq budget) = (Book.select hn q hq).val.val :=
  Nat.add_sub_of_le (Book.select hn q hq).property

theorem index_selected (hn : 513 ≤ n) (hq : Φ n ≤ q) (budget : n*q ≤ (8*N).log2) :
    depthIndex (selected hn q hq budget) = Book.select hn q hq :=
  Subtype.ext (Fin.ext (depth_selected hn hq budget))

theorem unit_power (hn : 513 ≤ n) (i : PageIndex n N) : cutoff (depth i) (n^5) = 1 := by
  have hi := (parameters hn (show Φ n ≤ depth i from (depthIndex i).property)).positive.2.1
  have h : cutoff (depth i) (n^5) ≤ 1 :=
    (cutoff_le_iff (show 0 < n^5 by exact pow_pos (show 0<n by omega) _)).mpr
      (by rw [one_mul];exact Nat.le_of_lt_succ (depthIndex i).val.isLt)
  exact Nat.le_antisymm h hi

/-- Every retained page is needed by a power that passes the numerical guard. -/
theorem each_requested (hn : 513 ≤ n) (i : PageIndex n N) :
    selected hn (depth i) (depthIndex i).property (depth_size (by omega) i) = i := by
  apply Fin.ext
  change cutoff (depth i) (cutoff (depth i) (n^5)) - Φ n = i.val
  rw [unit_power hn i]
  simp [cutoff,depth]

structure Pages (n N : ℕ) where
  table : Table (pageCount n N) (Entry n)

structure Pages.Valid (p : Pages n N) (C L : ℕ) (ρ : ℝ) : Prop where
  large : 513 ≤ n
  time : 2*(3*C+2+1) ≤ n
  reserve : 10504 ≤ L
  lo : 0 ≤ ρ
  hi : ρ ≤ 1
  rows : ∀ i, (p.table.read i).Valid (depth i) C L ρ

/-- Tabulation calls the source only on the addresses in the short interval. -/
def truncate (D : Catalog n C L ρ) (N : ℕ) : Pages n N :=
  ⟨tab fun i => page (D.row (depthIndex i))⟩

theorem truncate_valid (D : Catalog n C L ρ) (N : ℕ) : (truncate D N).Valid C L ρ := by
  refine ⟨D.large,D.time,D.reserve,D.lo,D.hi,?_⟩
  intro i
  simp only [truncate,read_tab]
  exact page_valid (D.row (depthIndex i))

theorem truncate_row (D : Catalog n C L ρ) (N : ℕ) (i : PageIndex n N) :
    (truncate D N).table.read i = (flatten D).row (depthIndex i) := by
  simp only [truncate,read_tab,flatten,Book.row,get_record]

def Pages.fetch (p : Pages n N) (h : p.Valid C L ρ) (q : ℕ) (hq : Φ n ≤ q)
    (ok : n*q ≤ (8*N).log2) :
    {y : Entry n // y.Valid (Book.select h.large q hq).val.val C L ρ} :=
  ⟨p.table.read (selected h.large q hq ok),by
    have e := h.rows (selected h.large q hq ok)
    rwa [depth_selected] at e⟩

def single (hn : 513 ≤ n) (hc : 2*(3*C+2+1) ≤ n) (hl : 10504 ≤ L)
    (lo : 0 ≤ ρ) (hi : ρ ≤ 1) (q : ℕ) (hq : Φ n ≤ q)
    (r : {y : Entry n // y.Valid (Book.select hn q hq).val.val C L ρ}) :
    Realized n q L ρ (catalogCost L C) :=
  r.val.build r.property hn hc hl lo hi (t:=cutoff q (n^5)) (parameters hn hq)

def Pages.build (p : Pages n N) (h : p.Valid C L ρ) (q : ℕ) (hq : Φ n ≤ q)
    (ok : n*q ≤ (8*N).log2) : Realized n q L ρ (catalogCost L C) :=
  single h.large h.time h.reserve h.lo h.hi q hq (p.fetch h q hq ok)

theorem truncate_eq (D : Catalog n C L ρ) (N q : ℕ) (hq : Φ n ≤ q)
    (ok : n*q ≤ (8*N).log2) :
    (truncate D N).build (truncate_valid D N) q hq ok =
      (flatten D).build (flatten_valid D) q hq := by
  have e : (truncate D N).fetch (truncate_valid D N) q hq ok =
      ⟨(flatten D).row (Book.select D.large q hq),(flatten_valid D).rows _⟩ := by
    apply Subtype.ext
    change (truncate D N).table.read (selected D.large q hq ok) = _
    rw [truncate_row,index_selected]
  exact congrArg (single D.large D.time D.reserve D.lo D.hi q hq) e

end ThinMatmul.BudgetTransfer.Flat
