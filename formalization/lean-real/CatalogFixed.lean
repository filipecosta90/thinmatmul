import CatalogTriples
import RamOffer

/-! One program generator per fixed positive gap, independent of the
matrix dimensions. The table entries are the unpowered seeds. -/
namespace ThinMatmul.WordRAM
open Real Cascade ShortListScale Compile BudgetTransfer
variable {a b c m : ℕ} {δ ε ρ x Y : ℝ}

structure Supplier where
  data : Compile.Machine
  rate : ℕ

def Supplier.offer (s : Supplier) (a b c : ℕ) : Option (Offer a b c) :=
  (s.data.execute a c b (s.rate*(a*c)) (s.rate*(a*c))).map fun p =>
    ⟨_,p.val.plan,p.property.1⟩

def Supplier.Covers (s : Supplier) (δ ε Y : ℝ) :=
  ∀ (a b c : ℕ), 0 < a → 0 < b → 0 < c → ∀ (ρ x : ℝ),
    δ ≤ ρ → ρ ≤ 1-δ → 0 ≤ x → Y ≤ x →
    2*(1-ρ)*x = lg a → 2*ρ*x = lg c → lg b ≤ (κ ρ-ε)*x →
    ∃ u : Offer a b c, s.offer a b c = some u ∧ u.Good s.rate

theorem fixed_supplier (hd : 0 < δ) (hs : δ ≤ 1/2) (he : 0 < ε) :
    ∃ (s : Supplier) (Y : ℝ), s.Covers δ ε Y := by
  obtain ⟨A,C,D,cp,g⟩ := machines hd hs (L:=184921) le_rfl
  obtain ⟨n₀,h₀⟩ := exists_nat_ge ((1+3*C)/ε)
  obtain ⟨n,⟨T,_,build⟩,big,pos⟩ :=
    (g.and ((Filter.eventually_ge_atTop n₀).and (Filter.eventually_ge_atTop 1))).exists
  have hn : 0 < n := pos
  have ample : 1+3*C ≤ ε*n := by
    rw [mul_comm ε]
    exact (div_le_iff₀ he).mp (h₀.trans (Nat.cast_le.mpr big))
  let H := factor (A+42) (Φ n)
  let m := ⌈1+H⌉₊
  refine ⟨⟨T,m⟩,3*(n:ℝ)*Φ n,?_⟩
  intro a b c ap bp hp ρ x lo hi xp huge ea ec fit
  obtain ⟨upper,yes⟩ := build ρ x lo hi huge
  let q := SharpBoundary.quotient (184921:ℕ) D n x
  have margin : (1+3*C)*q ≤ ε*x := by
    have eq := mul_le_mul_of_nonneg_left upper (by linarith : 0 ≤ 1+3*C)
    rw [← mul_div_assoc,le_div_iff₀ (by positivity : (0:ℝ)<n)] at eq
    apply le_of_mul_le_mul_right _ (by positivity : (0:ℝ)<n)
    unfold q
    linarith only [eq,mul_le_mul_of_nonneg_right ample xp]
  have le : lg b ≤ κ ρ*x := fit.trans (mul_le_mul_of_nonneg_right (by linarith) xp)
  have ba := (lg_le bp ap).mp (by
    rw [← ea]
    exact le.trans (mul_le_mul_of_nonneg_right (by unfold κ; nlinarith [sq_nonneg (1-ρ)]) xp))
  have bc := (lg_le bp hp).mp (by
    rw [← ec]
    exact le.trans (mul_le_mul_of_nonneg_right (by unfold κ; nlinarith [sq_nonneg ρ]) xp))
  have width : (b:ℝ) ≤ (2:ℝ)^(κ ρ*x-(1+3*C)*q) := by
    rw [← recover bp]
    exact rpow_le_rpow_of_exponent_le (by norm_num) (by linarith only [margin,fit])
  have row : rows ρ x = a := by rw [rows,side,ea,recover ap,Nat.ceil_natCast]
  have col : cols ρ x = c := by rw [cols,side,ec,recover hp,Nat.ceil_natCast]
  have size := vol_le ρ x
  change vol x ≤ (rows ρ x:ℝ)*cols ρ x at size
  rw [row,col] at size
  have high : 0 ≤ H := by unfold H factor;positivity
  have top : vol x*(1+H) ≤ ((m*(a*c):ℕ):ℝ) := by
    rw [Nat.cast_mul,Nat.cast_mul,mul_comm (m:ℝ)]
    exact mul_le_mul size (Nat.le_ceil _) (by positivity) (by positivity)
  have sv : savingFactor n q ≤ 1 := (discount_bound (M:=0) (q:=q) hn).2
  have hit := yes b (m*(a*c)) (m*(a*c)) width
    ((mul_le_mul_of_nonneg_left (by linarith : H ≤ 1+H) (by unfold vol;positivity : 0 ≤ vol x)).trans top)
    ((mul_le_mul_of_nonneg_left (add_le_add_right (mul_le_of_le_one_right high sv) _)
      (by unfold vol;positivity : 0 ≤ vol x)).trans top)
  rw [row,col] at hit
  obtain ⟨p,e⟩ := hit
  exact ⟨⟨_,p.val.plan,p.property.1⟩,congrArg (Option.map (fun w : Answer a c 3 b
    (m*(a*c)) (m*(a*c)) => (⟨_,w.val.plan,w.property.1⟩ : Offer a b c))) e,ba,bc,p.property.2.1⟩

end ThinMatmul.WordRAM
