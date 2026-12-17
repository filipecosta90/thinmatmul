import ResidueFinishXPlace
import ResidueFinishXUniform
import GradeMeterCost

/-! Uniform charges for the actual short column compiler. Charge
candidate search once for each digit and include both passive axes in
the address scans. The empty frame does not construct any digit table. -/
set_option autoImplicit false
set_option maxHeartbeats 1300000
set_option maxRecDepth 7500
namespace ThinMatmul.IntegralAlgebra.Modular.Expr.Select.Numeric
open BudgetTransfer.Flat Cascade.Compile
open Initial (radius)
open Initial.Replay (Decisions)
open Initial.Replay.GradeMeter (formIssue)
open ColumnX (Good stageOf)
open Population (ell)
variable {M n d b r N : ℕ} {hm : 0 < M}

def shortFee (hm : 0 < M) (n b r : ℕ) (xs : List (Part M)) :=
  bill hm (radius n) 0 0 (xs.length+1) (replicated b r (body hm (radius n) xs))
    (outerBook b r (schedule hm (radius n) xs)).entries (tag (code hm (radius n) xs))

theorem shortFee_le (l : Axes hm) (a : Decisions l) (q : Good n l)
    (xs : List (Part M)) (eq : axes hm xs = l) (b r : ℕ) :
    shortFee hm n b r xs ≤ price M 0 (radius n) 0 (l.length+1)
      (outerBook b r (Layer.Layout.cellSchedule (radius n) l)).size (Initial.width n) := by
  subst l
  have e : Emits hm (radius n) (body hm (radius n) xs) (stageOf _ a q).fs := by
    rw [body_eq hm _ _ a]
    exact columns_emit _ a q
  have len : (replicated b r (body hm (radius n) xs)).length ≤ 3 + 6*(xs.length+1) := by
    rw [replicated,List.length_map,List.length_map,body_eq hm _ _ a,program_length]
    simp only [axes,List.length_map]
    omega
  have elen : (axes hm xs).length = xs.length := List.length_map _
  rw [elen,← schedule_eq]
  refine bill_short (h:=radius n) (t:=0) (repeat_emits (repeat_emits e r) b) _ ?_ len
  intro z
  rw [tag,List.length_cons,List.length_cons,code_length,Nat.mul_succ]

abbrev Summary := Initial.Replay.GradeMeter.Form

def buildShort (hm : 0 < M) (n d : ℕ) (v : Summary) :=
  if v.occupied = 0 then (List.replicate (2+6*v.dims.length) [],[])
  else short hm n d v

def shortBill (hm : 0 < M) (n d : ℕ) (v : Summary) :=
  if v.occupied = 0 then 3+6*v.dims.length
  else
    let f := factorize hm v.dims
    f.2 + shortFee hm n (multiplicity n d v) (suffixLength n d v) f.1

def shortInput (M n N : ℕ) := M + n^31 + 1 + N
def shortLimit (M n N : ℕ) := 3 + 6*n^31 + n^31*scanPrice M + envelope (shortInput M n N)

theorem shortLimit_poly {f g h : ℕ → ℕ} (a : Poly f) (b : Poly g) (c : Poly h) :
    Poly (fun i => shortLimit (f i) (g i) (h i)) := by
  have z := b.power 31
  have p := (((a.add z).add (Poly.constant 1)).add c)
  exact (((Poly.constant 3).add ((Poly.constant 6).mul z)).add
    (z.mul (at_size scanPrice_poly a))).add (at_size envelope_poly p)

theorem short_price (l : Axes hm) (a : Decisions l) (hn : 513 ≤ n) (hu : d ≤ n^5)
    (q : Good n l) (fit : l.length ≤ d*ell n^2)
    (enough : b * ColumnX.padded n d * ColumnX.volume l ≤ N) :
    shortBill hm n d (formIssue l n d b) ≤ shortLimit M n N := by
  have lim : l.length ≤ n^31 :=
    (ColumnX.few l hn hu fit).trans (Nat.pow_le_pow_right (by omega) (by decide))
  have high := Initial.Replay.GradeMeter.capacity hn
  have width := Initial.width_bound hn
  have len : (formIssue l n d b).dims.length = l.length := List.length_map _
  unfold shortBill
  split
  · rw [len]
    unfold shortLimit
    omega
  rw [multiplicity_eq l q,suffix_length]
  have u : shortFee hm n b (ColumnX.suffix l n d)
      (factorize hm (formIssue l n d b).dims).1 ≤ envelope (shortInput M n N) := by
    have size := (ColumnX.slots_size l hn fit b).trans enough
    apply (shortFee_le l a q _ (factorize_eq l q) _ _).trans
    have sm : (outerBook b (ColumnX.suffix l n d)
        (Layer.Layout.cellSchedule (radius n) l)).size ≤ shortInput M n N :=
      size.trans (Nat.le_add_left _ _)
    refine le_trans (Nat.le_add_left _ (partsPrice M 0))
      (budget_le (P:=Initial.width n) (d:=l.length+1) (M:=M) (w:=0) (t:=0) (h:=radius n)
        ?_ (Nat.zero_le _) ?_ (Nat.zero_le _) ?_ sm ?_)
    all_goals unfold shortInput;omega
  have v := factorize_fee hm (formIssue l n d b).dims
  rw [len] at v
  exact Nat.add_le_add ((v.trans (Nat.mul_le_mul_right _ lim)).trans (Nat.le_add_left _ _)) u

end ThinMatmul.IntegralAlgebra.Modular.Expr.Select.Numeric
