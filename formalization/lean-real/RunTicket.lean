import RunReceipts
import TraceGains
import ThinMatmul.PackedFourierChain

/-!
# The three dot dimensions on a packed Fourier chain

We compare the exact integer payments in the chain with the
receipts from the ranked trace. The branch layouts must identify
the batches and the aggregate split counts on each pair. Individual
choices of ranks can vary throughout.
-/
namespace ThinMatmul.RunLoans
open Real SingleRun PackedFourier
open Population (ell r)
open ThinMatmul.Dyadic (level)
open PackedBranch (batches pools Layouts Shapes Dots Job Pools finalDots)
open ActualGains (Balanced)
noncomputable section
variable {μ : ℕ}
variable {n d s K : ℕ} {T : Trace s n μ} {V : Dots} {t : Ticket}
  {gs : List (List ℕ)} {ts us vs : List Ticket} {bands : List ℕ}

def Aligned (T : Trace s n μ) (bands : List ℕ) (t : Ticket) :=
  t.size = s ∧ batches t.blocks = T.group bands ∧
    ∃ F G : Shapes s, Nonempty (Layouts s t.blocks
      (pools (ZeroTilt.moves T) (level n) (ell n) bands) F G)

def Follows (T : Trace s n μ) (ts : List Ticket) :=
  List.Forall₂ (Aligned T) (mesh n).reverse ts

theorem trace_eq (h : List.Forall₂ (Aligned T) gs ts) :
    trace ts = gs.map T.group := by
  induction h with
  | nil => rfl
  | cons a _ ih =>
    rw [trace,List.map_cons,List.map_cons,← ih]
    exact congrArg (· :: _) a.2.1

theorem Follows.trace (h : Follows T ts) : PackedFourier.trace ts = T.lists := trace_eq h

def projection (i : Fin 3) (xs : List Pools) := xs.map (fun x => x i)

private theorem on_dot {F G : Shapes s} {bs : List (List Job)} {xs : List Pools}
    (h : Layouts s bs xs F G) (i : Fin 3)
    (ok : ∀ x ∈ projection i xs, PackedPool.Valid x) (H : ℕ) (V : Dots) :
    finalDots H bs V i = PackedPool.run H (V i) (projection i xs) := by
  induction h generalizing V with
  | done => rfl
  | @step j bs x xs F G W _ counts tail ih =>
    have vx : PackedPool.Valid (x i) := ok _ List.mem_cons_self
    have eq := (PackedPool.independent H (V i) (PackedBranch.events_spec j i).1 vx (counts i)).2
    rw [finalDots,ih (fun _ h => ok _ (List.mem_cons_of_mem _ h)),
      show projection i (x::xs) = (x i)::projection i xs by rfl,PackedPool.run,← eq]
    rfl

private theorem projected (T : Trace s n μ) (bands : List ℕ) (i : Fin 3) :
    projection i (pools (ZeroTilt.moves T) (level n) (ell n) bands) = blocks T i bands := by
  rw [projection,pools,List.map_map]
  rfl

theorem Aligned.receives [Fact (μ^2 ≤ n)] (h : Aligned T bands t) (hn : 257 ≤ n) (hs : 0 < s)
    (mem : bands ∈ mesh n) (i : Fin 3) :
    SingleRun.returned t.size n t.blocks i = (receipt T i bands).returned := by
  obtain ⟨eq,b,F,G,⟨u⟩⟩ := h
  have ok := valid_blocks T i hn bands
  rw [← projected] at ok
  have out := on_dot u i ok (n^50) (PackedFourier.loan s n)
  rw [projected,PackedFourier.loan,SingleRun.loan_eq] at out
  rw [receipt_return T i hn hs mem,SingleRun.returned,eq,PackedBranch.times,out,
    SingleRun.count,b]
  rfl

theorem roll_eq [Fact (μ^2 ≤ n)] (h : List.Forall₂ (Aligned T) gs ts)
    (hn : 257 ≤ n) (hs : 0 < s) (mem : ∀ g ∈ gs, g ∈ mesh n) (i : Fin 3) (V : Dots) :
    roll n V ts i = close (size 29 n s) (V i) (gs.map (receipt T i)) := by
  induction h generalizing V with
  | nil => rfl
  | cons a _ ih =>
    rw [roll,ih (fun _ h => mem _ (List.mem_cons_of_mem _ h)),List.map_cons,close,step,
      pay_eq,a.receives hn hs (mem _ List.mem_cons_self),a.1]
    rfl

theorem Follows.roll [Fact (μ^2 ≤ n)] (h : Follows T ts) (hn : 257 ≤ n) (hs : 0 < s)
    (i : Fin 3) (V : Dots) :
    PackedFourier.roll n V ts i = close (size 29 n s) (V i) (receipts T i) :=
  roll_eq h hn hs (fun _ m => List.mem_reverse.mp m) i V

/-- Every ticket receives the full dot on all three pairs. -/
def Ready (n : ℕ) : Dots → List Ticket → Prop
  | _, [] => True
  | V, t::ts => (∀ i, PackedFourier.loan t.size n i ≤ V i) ∧ Ready n (pay n V t) ts

theorem Ready.append (h : Ready n V ts) (g : Ready n (roll n V ts) us) :
    Ready n V (ts ++ us) := by
  induction ts generalizing V with
  | nil => exact g
  | cons t ts ih => exact ⟨h.1,ih h.2 g⟩

theorem ready_of_funded [Fact (μ^2 ≤ n)] (h : List.Forall₂ (Aligned T) gs ts)
    (hn : 257 ≤ n) (hs : 0 < s) (mem : ∀ g ∈ gs, g ∈ mesh n)
    (fs : ∀ i, funded (size 29 n s) (V i) (gs.map (receipt T i))) :
    Ready n V ts := by
  induction h generalizing V with
  | nil => trivial
  | cons a _ ih =>
    constructor
    · intro i
      rw [a.1,PackedFourier.loan,SingleRun.loan_eq]
      exact (fs i).1
    · apply ih (fun _ h => mem _ (List.mem_cons_of_mem _ h))
      intro i
      rw [pay_eq,a.receives hn hs (mem _ List.mem_cons_self),a.1]
      exact (fs i).2

def initial (K d : ℕ) : Dots := fun _ => 2^(K*d)
def final (K : ℕ) (a : Three n d μ) : Dots := fun i => (plans a i).final 29 K n d

structure Tickets (a : Three n d μ) (ts us vs : List Ticket) : Prop where
  a₁ : Follows a.a ts
  a₂ : Follows a.b us
  a₃ : Follows a.c vs

variable {a : Three n d μ}

theorem Tickets.trace (g : Tickets a ts us vs) :
    trace (ts ++ us ++ vs) = a.lists := by
  have eq (x y : List Ticket) : PackedFourier.trace (x++y) = PackedFourier.trace x ++ PackedFourier.trace y := List.map_append
  rw [eq,eq,g.a₁.trace,g.a₂.trace,g.a₃.trace]
  rfl

theorem Tickets.payments [Fact (μ^2 ≤ n)] (g : Tickets a ts us vs)
    (hn : 257 ≤ n) (hd : n ≤ d) (fs : ∀ i, (plans a i).financed 29 K n d) :
    Ready n (initial K d) (ts ++ us ++ vs) ∧
    roll n (initial K d) (ts ++ us ++ vs) = final K a := by
  obtain ⟨f,mid,_,endge,_⟩ := partition (by omega) hd
  have h₂ := f.trans_le mid
  have h₃ : 0 < last n d := by omega
  have one (i : Fin 3) :
      roll n (initial K d) ts i = (plans a i).one 29 K n d :=
    g.a₁.roll hn f i _
  have two (i : Fin 3) :
      roll n (initial K d) (ts++us) i = (plans a i).two 29 K n d := by
    rw [roll_append,g.a₂.roll hn h₂,one]
    rfl
  constructor
  · apply Ready.append
    · apply Ready.append
      · exact ready_of_funded g.a₁ hn f (fun _ h => List.mem_reverse.mp h) (fun i => (fs i).1)
      · apply ready_of_funded g.a₂ hn h₂ (fun _ h => List.mem_reverse.mp h)
        intro i
        rw [one]
        exact (fs i).2.1
    · apply ready_of_funded g.a₃ hn h₃ (fun _ h => List.mem_reverse.mp h)
      intro i
      rw [two]
      exact (fs i).2.2
  · funext i
    rw [roll_append,g.a₃.roll hn h₃,two]
    rfl

theorem balanced_receipts (T : Trace s n 0) (h : Balanced T) (hn : 257 ≤ n)
    (hd : n*r n*ell n ≤ d) (hu : d ≤ n^5) (roots : 0 < s) (hs : s ≤ 2*d)
    (i : Fin 3) : Bounds 29 800 n d s (rate i) (receipts T i) := by
  constructor
  · exact_mod_cast bills T i hn hd hu roots hs
  · rw [receipt_scores,ZeroTilt.sum_paid T i hn]
    apply (h i).trans
    exact mul_le_mul_of_nonneg_right (by norm_num) (by positivity)

theorem good_plans (a : Three n d 0) (hn : 257 ≤ n)
    (hd : n*r n*ell n ≤ d) (hu : d ≤ n^5)
    (h : Balanced a.a ∧ Balanced a.b ∧ Balanced a.c) (i : Fin 3) :
    Good (plans a i) 29 800 n d (rate i) := by
  have nd : n ≤ d := (Nat.le_mul_of_pos_right _ (Population.mesh_size hn).1).trans
    ((Nat.le_mul_of_pos_right _ (Population.ell_pos _)).trans hd)
  obtain ⟨p,q,_,e,g⟩ := partition (by omega) nd
  exact ⟨balanced_receipts a.a h.1 hn hd hu p (by omega) i,
    balanced_receipts a.b h.2.1 hn hd hu (by omega) (by omega) i,
    balanced_receipts a.c h.2.2 hn hd hu (by omega) (by omega) i⟩

/-- The rank calculation uses only the product of the two outer dimensions. -/
structure AreaDots (n d x y k K : ℕ) : Prop where
  xp : 0 < x
  yp : 0 < y
  kp : 0 < k
  sides : 2^(n*d+n*d) ≤ (x*2^(2*K*d))*(y*2^(2*K*d))

def CoreResult (K : ℕ) (a : Three n d μ) : Prop :=
  AreaDots n d (final K a 1) (final K a 2) (final K a 0) K ∧
  ∀ ts us vs, Tickets a ts us vs →
    trace (ts ++ us ++ vs) = a.lists ∧ Ready n (initial K d) (ts ++ us ++ vs) ∧
      roll n (initial K d) (ts ++ us ++ vs) = final K a

/-- An exact integer dot on every pair, independent of the chosen
transform orders. The trace determines the returned sizes. -/
def Result (K : ℕ) (a : Three n d 0) : Prop :=
  BudgetTransfer.Dots n d (final K a 1) (final K a 2) (final K a 0) (2*(K:ℝ)) ∧
  ∀ ts us vs, Tickets a ts us vs →
    trace (ts ++ us ++ vs) = a.lists ∧ Ready n (initial K d) (ts ++ us ++ vs) ∧
      roll n (initial K d) (ts ++ us ++ vs) = final K a

theorem result (a : Three n d 0) (hn : 257 ≤ n)
    (hd : n*r n*ell n ≤ d) (hu : d ≤ n^5)
    (h : Balanced a.a ∧ Balanced a.b ∧ Balanced a.c)
    (tiny : (4*(4*SingleRun.loan 29 n))^3 ≤ n^2) (hk : 184801 ≤ K) : Result K a := by
  have nd : n ≤ d := (Nat.le_mul_of_pos_right _ (Population.mesh_size hn).1).trans
    ((Nat.le_mul_of_pos_right _ (Population.ell_pos _)).trans hd)
  have k : 3*margin 800+1 ≤ K := by unfold margin; omega
  obtain ⟨fs,b⟩ := three_pairs (good_plans a hn hd hu h) hn hd tiny k
  have u : (K:ℝ)+3*(margin 800:ℝ) ≤ 2*K := by
    exact_mod_cast (show K+3*margin 800 ≤ 2*K by omega)
  have e := mul_le_mul_of_nonneg_right u (Nat.cast_nonneg (α:=ℝ) d)
  exact ⟨⟨b.xp,b.yp,b.kp,b.rows.trans e,b.cols.trans e,b.width.trans e⟩,
    fun _ _ _ g => ⟨g.trace,g.payments hn nd fs⟩⟩

theorem actual_dots (hk : 184801 ≤ K) :
    ∃ N : ℕ, ∀ n ≥ N, ∀ hn : 513 ≤ n, ∀ d, n*r n*ell n ≤ d → d ≤ n^5 →
      ∃ z, Result K (BudgetTransfer.traces hn d z) := by
  obtain ⟨N,h⟩ := eventual_loan 4 29
  refine ⟨N,?_⟩
  intro n big hn d hd hu
  obtain ⟨z,good⟩ := ActualGains.three hn d
  exact ⟨z,result _ (by omega) hd hu good (h n big) hk⟩

end
end ThinMatmul.RunLoans
