import SymmetricList

/-!
# Funding every group and passing its returned dot to the next run

A receipt records a single group's returned size on one pair, and
its nonnegative ideal gain in natural units. Only the quotient of
the incoming dot by the loan can be kept. The logarithmic estimate
below includes the floor in that quotient at each group.
-/
namespace ThinMatmul.RunLoans
open Real SingleRun
open Population (r ell)
noncomputable section
variable {n d s J E K L V : ℕ} {ρ : ℝ}

structure Receipt where
  returned : ℕ
  positive : 0 < returned
  score : ℝ
  nonneg : 0 ≤ score

def step (L V : ℕ) (g : Receipt) := V / L * g.returned

def close (L V : ℕ) : List Receipt → ℕ
  | [] => V
  | g :: gs => close L (step L V g) gs

def funded (L V : ℕ) : List Receipt → Prop
  | [] => True
  | g :: gs => L ≤ V ∧ funded L (step L V g) gs

def receiptCost (L : ℕ) (g : Receipt) :=
  |log (g.returned:ℝ) - log (L:ℝ) - g.score| + log 2

def bill (L : ℕ) (gs : List Receipt) := (gs.map (receiptCost L)).sum

def score (gs : List Receipt) := (gs.map Receipt.score).sum

theorem step_log (g : Receipt) (pos : 0 < L) (room : L ≤ V) :
    0 < step L V g ∧
    |log (step L V g:ℝ) - log (V:ℝ) - g.score| ≤ receiptCost L g := by
  have v := pos.trans_le room
  have q := Nat.div_pos room pos
  have out := g.positive
  have lower : L*(V/L) ≤ V := Nat.mul_div_le _ _
  have upper : V ≤ 2*(L*(V/L)) := by
    have := Nat.div_add_mod V L
    have := Nat.mod_lt V pos
    have := Nat.le_mul_of_pos_right L q
    omega
  have le := log_le_log (by positivity : 0 < (L:ℝ)*((V/L:ℕ):ℝ))
    (by exact_mod_cast lower : (L:ℝ)*((V/L:ℕ):ℝ) ≤ V)
  have ge := log_le_log (by positivity : 0 < (V:ℝ))
    (by exact_mod_cast upper : (V:ℝ) ≤ 2*((L:ℝ)*((V/L:ℕ):ℝ)))
  rw [log_mul (by positivity) (by positivity)] at le
  rw [log_mul (by positivity) (by positivity),log_mul (by positivity) (by positivity)] at ge
  refine ⟨Nat.mul_pos q out,?_⟩
  rw [step,Nat.cast_mul,log_mul (by positivity) (by positivity),receiptCost,abs_le]
  obtain ⟨a,b⟩ := abs_le.mp (le_refl |log (g.returned:ℝ) - log (L:ℝ) - g.score|)
  constructor <;> linarith [log_nonneg (by norm_num : 1 ≤ (2:ℝ))]

theorem log_room (hL : 0 < L) (hV : 0 < V) (h : log (L:ℝ) ≤ log (V:ℝ)) : L ≤ V := by
  exact_mod_cast (log_le_log_iff (by positivity) (by positivity)).mp h

theorem run_log (gs : List Receipt) (hL : 0 < L) (hV : 0 < V)
    (start : log (L:ℝ) + bill L gs ≤ log (V:ℝ)) :
    funded L V gs ∧ 0 < close L V gs ∧
    |log (close L V gs:ℝ) - log (V:ℝ) - score gs| ≤ bill L gs := by
  induction gs generalizing V with
  | nil => simp [funded,close,score,bill,hV]
  | cons g gs ih =>
    have pay : bill L (g::gs) = receiptCost L g + bill L gs := rfl
    have earned : score (g::gs) = g.score + score gs := rfl
    rw [pay] at start
    have nn : 0 ≤ bill L gs := by
      unfold bill
      apply List.sum_nonneg
      intro x hx
      obtain ⟨b,_,rfl⟩ := List.mem_map.mp hx
      exact add_nonneg (abs_nonneg _) (log_nonneg (by norm_num))
    have room := log_room hL hV (by
      have p : 0 ≤ receiptCost L g := add_nonneg (abs_nonneg _) (log_nonneg (by norm_num))
      linarith)
    obtain ⟨p,bound⟩ := step_log g hL room
    obtain ⟨ok,final,h⟩ := ih p (by linarith [(abs_le.mp bound).1,g.nonneg])
    refine ⟨⟨room,ok⟩,final,?_⟩
    rw [close,pay,earned,abs_le]
    have x := abs_le.mp h
    have y := abs_le.mp bound
    constructor <;> linarith

theorem prefix_room {u v : List Receipt} (h : funded L V (u++v)) (g : Receipt)
    (tail : List Receipt) (e : v = g::tail) : L ≤ close L V u := by
  subst v
  induction u generalizing V with
  | nil => exact h.1
  | cons a u ih => exact ih h.2

def size (J n s : ℕ) := 2^(loan J n*s)

def margin (E : ℕ) := 2*E + 60000

structure Bounds (J E n d s : ℕ) (ρ : ℝ) (gs : List Receipt) : Prop where
  fees : bill (size J n s) gs ≤ (E:ℝ)*d
  gain : |score gs - ρ * (n:ℝ) * s * log 2| ≤ 10000 *((s:ℝ) + n*(r n:ℝ))

variable {gs : List Receipt}

theorem half_log : 1/2 ≤ log 2 := by
  have h := one_sub_inv_le_log_of_pos (by norm_num : (0:ℝ)<2)
  norm_num at h
  linarith

theorem binary (e : ℕ) : log ((2^e:ℕ):ℝ) = e * log 2 := by
  rw [Nat.cast_pow,Nat.cast_ofNat,log_pow]

theorem Bounds.total (h : Bounds J E n d s ρ gs) (hd : n*r n*ell n ≤ d) (hs : s ≤ 2*d) :
    bill (size J n s) gs + |score gs - ρ * (n:ℝ) * s * log 2| ≤
      (margin E:ℝ)*d*log 2 := by
  have a : (n:ℝ)*(r n:ℝ) ≤ d := by
    exact_mod_cast (Nat.le_mul_of_pos_right _ (Population.ell_pos _)).trans hd
  have b : (s:ℝ) ≤ 2*d := by exact_mod_cast hs
  apply (add_le_add h.fees h.gain).trans
  refine le_trans ?_ (mul_le_mul_of_nonneg_left half_log (by positivity))
  unfold margin
  push_cast
  linarith

theorem Bounds.run (h : Bounds J E n d s ρ gs) (hd : n*r n*ell n ≤ d) (hs : s ≤ 2*d)
    (hV : 0 < V)
    (start : (loan J n:ℝ)*s + (margin E:ℝ)*d ≤ logb 2 (V:ℝ)) :
    let L := size J n s
    funded L V gs ∧ 0 < close L V gs ∧
    |logb 2 (close L V gs:ℝ) - logb 2 (V:ℝ) - ρ*n*s| ≤ (margin E:ℝ)*d := by
  have p : 0 < log 2 := by linarith [half_log]
  have cap := h.total hd hs
  rw [logb,le_div_iff₀ p] at start
  have room : log (size J n s:ℝ) + bill (size J n s) gs ≤ log (V:ℝ) := by
    rw [show log (size J n s:ℝ) = (loan J n:ℝ)*s*log 2 by rw [size,binary,Nat.cast_mul]]
    linarith [abs_nonneg (score gs - ρ * (n:ℝ) * s * log 2)]
  obtain ⟨f,hp,c⟩ := run_log gs (by unfold size; positivity) hV room
  refine ⟨f,hp,?_⟩
  rw [logb,logb,← sub_div,div_sub' p.ne',mul_comm (log 2),abs_div,abs_of_pos p,div_le_iff₀ p]
  refine le_trans ?_ cap
  rw [show log (close (size J n s) V gs:ℝ) - log (V:ℝ) - ρ*n*s*log 2 =
    (log (close (size J n s) V gs:ℝ) - log (V:ℝ) - score gs) +
      (score gs - ρ*n*s*log 2) by ring]
  exact (abs_add_le ..).trans (add_le_add_left c _)

structure Plan where
  a : List Receipt
  b : List Receipt
  c : List Receipt

structure Good (P : Plan) (J E n d : ℕ) (ρ : ℝ) : Prop where
  a : Bounds J E n d (first n d) ρ P.a
  b : Bounds J E n d (second n d) ρ P.b
  c : Bounds J E n d (last n d) ρ P.c

namespace Plan
variable (P : Plan)

def one (J K n d : ℕ) := close (size J n (first n d)) (2^(K*d)) P.a
def two (J K n d : ℕ) := close (size J n (second n d)) (P.one J K n d) P.b
def final (J K n d : ℕ) := close (size J n (last n d)) (P.two J K n d) P.c

def financed (J K n d : ℕ) :=
  funded (size J n (first n d)) (2^(K*d)) P.a ∧
  funded (size J n (second n d)) (P.one J K n d) P.b ∧
  funded (size J n (last n d)) (P.two J K n d) P.c

end Plan

private theorem coverage {a b : ℕ} (h : b*(4*L) ≤ a*n) (hρ : 1/4 ≤ ρ) :
    (L:ℝ)*b ≤ ρ*n*a := by
  have l : (b:ℝ)*(4*L) ≤ (a:ℝ)*n := by exact_mod_cast h
  linarith only [l,mul_le_mul_of_nonneg_right hρ (by positivity : 0 ≤ (a:ℝ)*n)]

theorem capital (K d : ℕ) : logb 2 ((2^(K*d):ℕ):ℝ) = (K:ℝ)*d := by
  rw [logb,binary,Nat.cast_mul,mul_div_cancel_right₀ _ (by linarith [half_log])]

theorem three_runs {P : Plan} (h : Good P J E n d ρ) (hn : 8 ≤ n) (hd : n*r n*ell n ≤ d)
    (nd : n ≤ d) (tiny : (4*(4*loan J n))^3 ≤ n^2) (hk : 3*margin E+1 ≤ K)
    (hρ : 1/4 ≤ ρ) :
    P.financed J K n d ∧ 0 < P.final J K n d ∧
    |logb 2 (P.final J K n d:ℝ) - 2*ρ*n*d| ≤ (K+3*(margin E:ℝ))*d := by
  obtain ⟨a,b,c⟩ := loans hn nd tiny
  have init : (first n d:ℝ)*(4*loan J n) ≤ d := by exact_mod_cast a
  have mid := coverage b hρ
  have fin := coverage c hρ
  have big : 3*(margin E:ℝ)+1 ≤ K := by exact_mod_cast hk
  have dd := mul_le_mul_of_nonneg_right big (Nat.cast_nonneg (α:=ℝ) d)
  have cost : 0 ≤ (margin E:ℝ)*d := by positivity
  have gain : 0 ≤ ρ*n*(first n d:ℝ) :=
    mul_nonneg (mul_nonneg (by linarith) (Nat.cast_nonneg _)) (Nat.cast_nonneg _)
  have sum := (partition hn nd).total
  have x : (loan J n:ℝ)*(first n d) + (margin E:ℝ)*d ≤ logb 2 ((2^(K*d):ℕ):ℝ) := by
    rw [capital]
    linarith [Nat.cast_nonneg (α:=ℝ) d]
  obtain ⟨pa,ha,ea⟩ := h.a.run hd (by omega) (by positivity) x
  rw [capital] at ea
  change |logb 2 (P.one J K n d:ℝ) - (K:ℝ)*d - _| ≤ _ at ea
  have y : (loan J n:ℝ)*(second n d) + (margin E:ℝ)*d ≤ logb 2 (P.one J K n d:ℝ) := by
    linarith only [mid,(abs_le.mp ea).1,dd,cost,Nat.cast_nonneg (α:=ℝ) d]
  obtain ⟨pb,hb,eb⟩ := h.b.run hd (by omega) ha y
  change |logb 2 (P.two J K n d:ℝ) - logb 2 (P.one J K n d:ℝ) - _| ≤ _ at eb
  have z : (loan J n:ℝ)*(last n d) + (margin E:ℝ)*d ≤ logb 2 (P.two J K n d:ℝ) := by
    linarith only [fin,(abs_le.mp ea).1,(abs_le.mp eb).1,dd,gain,Nat.cast_nonneg (α:=ℝ) d]
  obtain ⟨pc,hc,ec⟩ := h.c.run hd (by omega) hb z
  change |logb 2 (P.final J K n d:ℝ) - logb 2 (P.two J K n d:ℝ) - _| ≤ _ at ec
  refine ⟨⟨pa,pb,pc⟩,hc,?_⟩
  have sumR : (first n d:ℝ)+second n d+last n d = 2*(d:ℝ) := by exact_mod_cast sum
  rw [abs_le]
  have a' := abs_le.mp ea
  have b' := abs_le.mp eb
  have c' := abs_le.mp ec
  constructor <;> linarith only [a',b',c',congrArg (fun w => ρ*n*w) sumR,
    show 0 ≤ (K:ℝ)*d by positivity]

-- extra
def rate (i : Fin 3) : ℝ := if i = 0 then 1/4 else 1/2

/-- The YZ pair, held out on 0, gives the width. Pairs 1 and 2 give the two sides. -/
theorem three_pairs {P : Fin 3 → Plan} (h : ∀ i, Good (P i) J E n d (rate i))
    (hn : 257 ≤ n) (hd : n*r n*ell n ≤ d)
    (tiny : (4*(4*loan J n))^3 ≤ n^2) (hk : 3*margin E+1 ≤ K) :
    (∀ i, (P i).financed J K n d) ∧
    BudgetTransfer.Dots n d ((P 1).final J K n d) ((P 2).final J K n d)
      ((P 0).final J K n d) (K+3*(margin E:ℝ)) := by
  have nd : n ≤ d := (Nat.le_mul_of_pos_right _ (Population.mesh_size hn).1).trans
    ((Nat.le_mul_of_pos_right _ (Population.ell_pos _)).trans hd)
  have each := fun i => three_runs (h i) (by omega) hd nd tiny hk (by unfold rate; split <;> norm_num)
  refine ⟨fun i => (each i).1,(each 1).2.1,(each 2).2.1,(each 0).2.1,?_,?_,?_⟩
  · convert (each 1).2.2 using 3
    norm_num [rate]
  · convert (each 2).2.2 using 3
    norm_num [rate]
  · convert (each 0).2.2 using 3
    norm_num [rate]
    ring

theorem eventually_dots (J E K : ℕ) (hk : 3*margin E+1 ≤ K) :
    ∃ N : ℕ, ∀ n ≥ N, ∀ d, n*r n*ell n ≤ d →
      ∀ P : Fin 3 → Plan, (∀ i, Good (P i) J E n d (rate i)) →
      (∀ i, (P i).financed J K n d) ∧
      BudgetTransfer.Dots n d ((P 1).final J K n d) ((P 2).final J K n d)
        ((P 0).final J K n d) (K+3*(margin E:ℝ)) := by
  obtain ⟨N,ok⟩ := eventual_loan 4 J
  exact ⟨max 257 N,fun n hn d hd _ h => three_pairs h (by omega) hd (ok n (by omega)) hk⟩

end
end ThinMatmul.RunLoans
