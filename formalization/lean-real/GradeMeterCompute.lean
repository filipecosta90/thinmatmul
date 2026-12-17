import GradeMeterTraffic

/-! The grade producer runs one mixed-radix pass. It then counts
both directions at each parity, reusing the first direction for the
third shear. No value on the factor axis itself is queried. -/
set_option autoImplicit false
set_option maxHeartbeats 850000
set_option maxRecDepth 5100
namespace ThinMatmul.IntegralAlgebra.Initial.Replay.GradeMeter

def digit (h p : ℕ) (dir : Bool) (l : List ℕ) : Bill Fraction :=
  let u := tally h p dir l
  let v := tally h p dir ((List.finRange (h+1)).map Fin.val)
  let a := u.out * (h+1)
  let b := l.length * v.out
  ⟨⟨(a:ℤ) - (b:ℤ),h+1⟩,
    u.fee + v.fee + 24*word (l.length+(h+1)+a) (l.length+(h+1)+b)⟩

theorem digit_eq (h p : ℕ) (dir : Bool) (l : List ℕ) :
    (digit h p dir l).out = fraction h p dir l := by
  simp only [digit,tally_eq,fraction,hits,List.countP_map,Function.comp_def]

theorem top_le (h p : ℕ) (dir : Bool) (l : List ℕ) :
    (fraction h p dir l).top.natAbs ≤ l.length*(h+1) := by
  have a := Nat.mul_le_mul_right (h+1)
    (List.countP_le_length (l:=l) (p:=flag h p dir))
  have b := Nat.mul_le_mul_left l.length (hits_le (h:=h) p dir)
  unfold fraction
  dsimp only
  omega

def oneDigit (A : ℕ) :=
  (1+16*A)*word (2*A+1) (2*A+1) + (1+16*A)*word (2*A+1) (2*A+1) +
    24*word (A+A+A*A) (A+A+A*A)

theorem digit_fee {h p A : ℕ} (dir : Bool) (l : List ℕ) (size : l.length ≤ A)
    (hh : h+1 ≤ A) (hp : p ≤ A) (small : ∀ x ∈ l, x ≤ A) :
    (digit h p dir l).fee ≤ oneDigit A := by
  let b := (List.finRange (h+1)).map Fin.val
  have len : b.length = h+1 := by simp [b]
  have bb : ∀ x ∈ b, x ≤ A := by
    intro x hx
    obtain ⟨j,_,rfl⟩ := List.mem_map.mp hx
    exact j.isLt.le.trans hh
  have first : (tally h p dir l).out ≤ A := by
    rw [tally_eq];exact List.countP_le_length.trans size
  have last : (tally h p dir b).out ≤ A := by
    rw [tally_eq];exact List.countP_le_length.trans (len.le.trans hh)
  let more : ∀ v ≤ A, (1+16*v)*word (2*A+1) (2*A+1) ≤
      (1+16*A)*word (2*A+1) (2*A+1) := fun _ hv => Nat.mul_le_mul_right _ (by omega)
  have d := Nat.add_le_add size hh
  exact Nat.add_le_add (Nat.add_le_add
    ((tally_fee dir l size (by omega) hp small).trans (more _ size))
    ((tally_fee dir b (len.le.trans hh) (by omega) hp bb).trans (more _ (len.le.trans hh))))
    (Nat.mul_le_mul_left 24 (word_le (Nat.add_le_add d (Nat.mul_le_mul first hh))
      (Nat.add_le_add d (Nat.mul_le_mul size last))))

def pair (h p : ℕ) (l : List ℕ) : Bill (List Fraction) :=
  let u := digit h p true l
  let v := digit h p false l
  ⟨[zero,u.out,v.out,u.out],u.fee + v.fee⟩

def compute (f : Form) (h k : ℕ) : Bill (List Fraction) :=
  if k < f.occupied then
    let z := peel h f.dims k
    let u := pair h 0 z.out.2
    let v := pair h 1 z.out.2
    ⟨[zero] ++ (u.out ++ v.out ++ if f.root then [zero] else []) ++ [zero],
      z.fee + (u.fee + v.fee) + 64*word k f.occupied⟩
  else
    ⟨[zero] ++ List.replicate (count f.root) zero ++ [zero],64*word k f.occupied⟩

theorem compute_eq (f : Form) (h k : ℕ) : (compute f h k).out = f.get h k := by
  simp only [compute,Form.get,emit]
  split
  · simp only [bank,pair,round,digit_eq,(peel_eq h f.dims k).1]
  · rfl

def cap (A N : ℕ) :=
  (1+16*A) * word N A + (oneDigit A + oneDigit A + (oneDigit A + oneDigit A))
    + 64*word N N

structure Fits (f : Form) (h A N : ℕ) : Prop where
  occupied : f.occupied ≤ N
  height : h+1 ≤ A
  length : f.dims.length ≤ A
  axes : ∀ a ∈ f.dims, a ≤ A

theorem charged {h k A N : ℕ} {f : Form} (c : Fits f h A N) (lt : k < N) :
    (compute f h k).fee ≤ cap A N := by
  have base := Nat.mul_le_mul_left 64 (word_le lt.le c.occupied)
  unfold compute cap
  split
  · have e := peel_eq h f.dims k
    have len := e.2.2.1.le.trans c.length
    have small : ∀ x ∈ (peel h f.dims k).out.2, x ≤ A :=
      fun x hx => (e.2.2.2 x hx).trans (Nat.le_of_succ_le c.height)
    have bnd (p : ℕ) (hp : p ≤ 1) :
        (pair h p (peel h f.dims k).out.2).fee ≤ oneDigit A + oneDigit A := by
      have le : p ≤ A := hp.trans ((Nat.succ_pos _).trans_le c.height)
      exact Nat.add_le_add (digit_fee true _ len c.height le small)
        (digit_fee false _ len c.height le small)
    have x := (peel_fee f.dims lt.le c.height c.axes).trans
      (Nat.mul_le_mul_right _ (Nat.add_le_add_left (Nat.mul_le_mul_left 16 c.length) 1))
    exact Nat.add_le_add (Nat.add_le_add x (Nat.add_le_add (bnd 0 (by decide)) (bnd 1 le_rfl))) base
  exact base.trans (Nat.le_add_left ..)

end ThinMatmul.IntegralAlgebra.Initial.Replay.GradeMeter
