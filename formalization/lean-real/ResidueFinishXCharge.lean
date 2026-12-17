import ResidueFinishXSerial

/-! The setup charge covers the repeated numeric schedules and the
construction of the list of moves. On an edge, count the instructions
that construct the signed expression tree, traversal of the lifted
position, and the actual number of probes of the source index. A
single conservative arithmetic fee covers a prime power, a division,
and scalar operations. Evaluating the tree is charged separately. -/
set_option autoImplicit false
set_option maxHeartbeats 1000000
set_option maxRecDepth 6300
namespace ThinMatmul.IntegralAlgebra.Modular.Expr.Select.Numeric
open BudgetTransfer.Flat.Sweep.Trial
variable {M P H : ℕ} {hm : 0 < M} {S : Type}

def writes : Expr M → ℕ
  | .int a => 8 + a.natAbs.log2
  | .inv => 1
  | .rootPower _ e => 12 + e.log2
  | .add x y | .mul x y => writes x + writes y + 4
  | .neg x => writes x + 2

theorem writes_le (x : Expr M) : writes x ≤ 12*x.size := by
  induction x <;> simp only [writes,size] <;> omega

theorem amplify_writes (x : Expr M) (h : ℕ) :
    writes (amplify x h) = writes x + h*(12+M.log2) := by
  induction h with
  | zero => simp [amplify]
  | succ h ih =>
    rw [amplify,writes,ih,writes,Int.natAbs_natCast,Nat.succ_mul]
    omega

theorem ratio_writes (M w t : ℕ) :
    writes (ratio M w t) = 8 + t*(12+(M/w).log2) := by
  induction t with
  | zero => simp [ratio,writes]
  | succ t ih =>
    rw [ratio,writes,ih,writes,Int.natAbs_natCast,Nat.succ_mul]
    omega

theorem iterate_writes (p : Part M) (b : Bool) (n : ℕ) (i j : Fin p.size) :
    writes (iterate p b (n+2) i j) = writes (iterate p b n (Fourier.J i) j) +
      (if b then 17 + (M/p.size).log2 else 12 + p.size.log2) := by
  cases b <;> simp only [iterate,↓reduceIte,Bool.false_eq_true,reciprocal,writes,Int.natAbs_natCast] <;>
    omega

def unit (M w h t d N : ℕ) :=
  let z := M+w+h+t+d+N+4
  powFee z+divCost z+unitCost z+1

/-- One setup budget per axis for schedule products and lifted map
closures, a copy allowance, then one traversal per move and per row. -/
def headers (t d N : ℕ) :=
  32*(t+1)*(d+1) + 64*(d+1)*(N+1) + 64*(d+1)^2 +
    16*(3+6*d)*(N+1)*(d+1)

def record (d : ℕ) (f : S → List ℕ) (book : List (List ℕ)) (x : S × Expr M) :=
  16*(d+1) + writes x.2 + (seek (f x.1) book).2

def records (d : ℕ) (f : S → List ℕ) (rs : List S) (fs : Moves M S) :=
  let book := rs.map f
  ((selected fs rs).map (record d f book)).sum

def each (M H d N : ℕ) :=
  16*(d+1) + 12*(axisSize M H+1) + (1+N*(4+4*(2*d)))

theorem records_bound {fs : Moves M S} {gs : StepList hm S P}
    (ok : Emits hm H fs gs) (rs : List S) {f : S → List ℕ} {d : ℕ}
    (hf : ∀ x, (f x).length = 2*d) :
    records d f rs fs ≤ fs.length*(rs.length*(P+1))*each M H d rs.length := by
  apply le_trans _ (Nat.mul_le_mul_right _ (ok.count rs))
  dsimp only [records]
  have b := ok.ordered rs
  generalize selected fs rs = xs at b ⊢
  generalize expected gs rs = ys at b
  induction b with
  | nil => simp
  | @cons x y xs ys e _ ih =>
    rw [List.map_cons,List.sum_cons,List.length_cons,Nat.succ_mul,add_comm (_*_)]
    refine Nat.add_le_add ?_ ih
    have p := seek_fee (f x.1) (rs.map f)
    rw [hf,List.length_map] at p
    exact Nat.add_le_add (Nat.add_le_add_left
      ((writes_le _).trans (Nat.mul_le_mul_left _ e.2.1)) _) p

def bill (hm : 0 < M) (h w t d : ℕ) (fs : Moves M S) (rs : List S) (f : S → List ℕ) :=
  (headers t d rs.length + records d f rs fs)*unit M w h t d rs.length +
    evalCost hm (h+t) fs rs

def price (M w h t d N P : ℕ) :=
  let edges := (3+6*d)*(N*(P+1))
  (headers t d N + edges*each M (h+t) d N)*unit M w h t d N +
    (Digits.setupPrice M + edges*cap (axisSize M (h+t)+1))

theorem bill_bound {h w t d : ℕ} {fs : Moves M S} {gs : StepList hm S P}
    (ok : Emits hm (h+t) fs gs) (rs : List S) {f : S → List ℕ}
    (hf : ∀ x, (f x).length = 2*d) (len : fs.length = 3+6*d) :
    bill hm h w t d fs rs f ≤ price M w h t d rs.length P := by
  have c := records_bound ok rs hf
  have e := (ok.evaluate rs).2
  rw [len] at c e
  exact Nat.add_le_add (Nat.mul_le_mul_right _ (Nat.add_le_add_left c _)) e
end ThinMatmul.IntegralAlgebra.Modular.Expr.Select.Numeric
