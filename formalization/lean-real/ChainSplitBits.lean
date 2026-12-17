import ChainEdgeControl

/-! Coefficient heights of the actual two diagonal matrices on a fine
residue. The estimate also applies to their inverse maps. -/
namespace ThinMatmul.ChainRows.Prefix.Machine.Edge.SplitHeight
open IntegralAlgebra ReaderSwap ReaderResidue PolynomialSplit
open SmoothOrders (orders)
variable {m n d h a b t : ℕ} {s : Bool}
abbrev H (b : ℕ) (x : E m) := Height (orders m) x b

theorem minus {x y : E m} (hx : H a x) (hy : H b y) : H (a+b) (x-y) := by
  have ny : H b (-y) := by
    intro i
    erw [coord_neg (R:=E m) (tower m).D i y,Int.natAbs_neg]
    exact hy i
  rw [show x-y = x + -y by grind]
  exact hx.add ny

theorem readH {u v : ℕ} {f : Grid u v → E m} (hf : ∀ i, H a (f i)) (i j : ℕ) :
    H a (ReaderSwap.read f i j) := by
  unfold ReaderSwap.read
  split
  · split
    · exact hf _
    exact Height.zero _ _
  exact Height.zero _ _

theorem coeffH {f : QuotientRows (E m) s n} (hf : ∀ i, H a (f i)) (j : Grid (a1 s n) (n+1)) :
    H ((n+1)*a) (coeff f j) := by
  cases s with
  | false => exact (hf j).weaken (Nat.le_mul_of_pos_left _ (Nat.succ_pos _))
  | true =>
    have fw (i k : ℕ) : H (i*a) (forward f i k) := by
      induction i generalizing k with
      | zero => exact Height.zero _ _
      | succ i ih =>
        rw [forward,Nat.succ_mul,Nat.add_comm]
        exact (readH hf _ _).add (ih _)
    have bw (i k : ℕ) : H (i*a) (backward f i k) := by
      induction i generalizing k with
      | zero => exact Height.zero _ _
      | succ i ih =>
        rw [backward,Nat.succ_mul]
        exact minus (ih _) (readH hf _ _)
    change H _ (solve f j.1.val j.2.val)
    unfold solve
    split
    · exact (fw _ _).weaken (Nat.mul_le_mul_right _ (by omega))
    exact (bw _ _).weaken (Nat.mul_le_mul_right _ j.2.isLt.le)

theorem dirs {x : Exchange (E m) s n} (hx : ∀ i, H a (x i)) (z : Copy s n) (k : Fin (n+1)) :
    H (a+a) (directions x z k) := by
  apply minus
  all_goals split
  all_goals first | exact readH hx _ _ | exact Height.zero _ _

theorem quot {x : ReaderSwap.Array (E m) s n} (hx : ∀ i k, H a (x i k))
    (z : Grid (n+1) (a1 s n)) : H (p s n*a) (quotient x z) := by
  unfold quotient
  apply Height.weaken (Height.sum _ _ (a:=a) ?_) (by rw [List.length_finRange])
  intro j
  unfold shifted
  split
  · split
    · exact hx _ _
    exact Height.zero _ _
  exact Height.zero _ _

theorem shiftH {x : Poly (E m)} (hx : ∀ i, H a (x i)) (k j : ℕ) : H a (shift k x j) := by
  unfold shift
  split
  · exact hx _
  exact Height.zero _ _

theorem back {f : Rows (E m) t} {e : Poly (E m)} (hf : ∀ j k, H a (f j k))
    (he : ∀ k, H b (e k)) (j : Fin (t+1)) (k : ℕ) :
    H (t*a+b) (BinarySplit.backwards 1 t f e j k) := by
  induction t generalizing k with
  | zero =>
    rw [show j = 0 by omega,Nat.zero_mul,Nat.zero_add]
    exact he _
  | succ t ih =>
    rw [Nat.succ_mul]
    cases j using Fin.cases with
    | zero =>
      rw [show t*a+a+b = a+(t*a+b) by omega]
      exact (hf 0 k).add (shiftH (fun v => ih (f:=tail f) (fun j => hf _) 0 v) 1 k)
    | succ j =>
      exact (ih (f:=tail f) (fun j => hf _) j k).weaken (by omega)

def repair (s : Bool) (n a : ℕ) := a+((n+1)*(p s n*a)+(n+1)*(p s n*a))

theorem undoH {x : ReaderSwap.Array (E m) s n} (hx : ∀ i k, H a (x i k))
    (i : Fin (n+1)) (j : Fin (p s n+1)) (k : ℕ) :
    H (p s n*repair s n a+p s n*repair s n a) (decode x i j k) := by
  have hr (z u) : H (repair s n a) (restore x z u) :=
    minus (hx _ _) (dirs (coeffH (quot hx)) _ _)
  have rowH (z u) : H (repair s n a) (ReaderSwap.row (restore x) i z u) := by
    unfold ReaderSwap.row
    split
    · exact hr _ _
    exact Height.zero _ _
  apply back rowH
  intro v r
  erw [coord_neg (R:=E m) (tower m).D,Int.natAbs_neg]
  have t := Height.sum (List.finRange (p s n))
    (fun j => shift j.val (ReaderSwap.row (restore x) i j) (p s n+v))
    (fun j => shiftH (rowH j) _ _)
  rw [List.length_finRange] at t
  exact t r

theorem synthesisH {f : Children (E m) s n} (hf : ∀ i j k, H a (f i j k)) (z k) :
    H (a+a) (synthesis f z k) := by
  simp only [synthesis,BinarySplit.U,sub_at]
  exact minus (hf _ _ _) (shiftH (hf _ _) _ _)

theorem ordinary (hn : 0 < n) (hd : 0 < d) (r : Fin d) (x : OrdGrid s n hd h r → E m)
    (hx : ∀ i, H a (x i)) (z : OrdGrid s n hd h r) :
    H ((a+a)+((a+a)+(a+a))) ((ordinaryMatrix (E m) s hn hd h r).f x z) ∧
    H (p s n*repair s n a+p s n*repair s n a) ((ordinaryMatrix (E m) s hn hd h r).g x z) := by
  constructor
  · change H _ ((ordinaryIso (E m) s hn hd h r).run x z)
    rw [ordinary_run]
    have hf (i j k) : H a ((fillChild hd r x z.1).val i j k) := by
      simp only [fillChild]
      split
      · exact hx _
      exact Height.zero _ _
    exact minus (synthesisH hf _ _) (dirs (fun _ => synthesisH hf _ _) _ _)
  · have hf (i j) : H a ((fillParent hn hd r x z.1).val i j) := by
      simp only [fillParent]
      split
      · exact hx _
      exact Height.zero _ _
    exact undoH hf _ _ _

theorem exchange (hn : 0 < n) (hd : 0 < d) (div : d ∣ h) (r : Fin d)
    (x : ExGrid s n hd h r → E m) (hx : ∀ i, H a (x i)) (z : ExGrid s n hd h r) :
    H ((n+1)*a) ((exchangeMatrix (E m) s hn hd div r).f x z) ∧
    H (p s n*(a+a)) ((exchangeMatrix (E m) s hn hd div r).g x z) := by
  constructor
  · exact coeffH (s:=s) (n:=n) (f:=reverseDegree (s:=s) (n:=n)
      (fun i => x (restoreIndex hd div r (reverseIndex hd div r z.1),i)))
      (fun _ => hx _) _
  · change H _ ((exchangeIso (E m) s hn hd div r).undo x z)
    rw [exchange_undo]
    exact quot (dirs (x:=fun i => x (z.1,i.2,i.1)) (fun _ => hx _)) _

end ThinMatmul.ChainRows.Prefix.Machine.Edge.SplitHeight
