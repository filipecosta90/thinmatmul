import WindowEncode

/-! Typed sparse matrices and rational stop masks, including padding
positions, finite indices, array lengths, all row coefficients and clocks. -/
set_option autoImplicit false
set_option maxRecDepth 5500
set_option maxHeartbeats 1450000
namespace ThinMatmul.BudgetTransfer.Flat.Writing
open Writer Layer SmoothOrders
variable {m s P M : ℕ}

def linkFee (M : ℕ) := width M + repeatFee M (width M)

def link (m s M : ℕ) : Writer (Fin s × Coeff m) (linkFee M) :=
  (bounded s M).pair ((integer M).tabular _ M)

def lineFee (M : ℕ) := linkFee M + repeatFee M (linkFee M)

def line (m s P M : ℕ) : Writer (Row (Coeff m) (Fin s) P) (lineFee M) :=
  let v := link m s M
  (v.pair (v.many M)).via (fun r => (r.main,r.extra)) fun p =>
    if h : p.2.length ≤ P then some ⟨p.1,p.2,h⟩ else none

def sparseFee (M : ℕ) := repeatFee M (repeatFee M (lineFee M))

def sparse (m s P M : ℕ) : Writer (Code m s P) (sparseFee M) :=
  ((line m s P M).tabular _ M).many M

theorem sparse_ok (u : Code m s P) (cap : u.length ≤ M) (slots : s ≤ M)
    (dim : Fourier.rank (orders m) ≤ M) (fan : P ≤ M)
    (h : ∀ z ∈ Payload.cells (m:=m) u, z.natAbs ≤ 2^(M*M+M)) :
    (sparse m s P M).Good u := by
  refine many_ok _ _ cap (fun a ha => table_ok _ _ slots (fun r hr => ?_))
  have per (v : Fin s × Coeff m) (hv : v ∈ r.main :: r.extra) :
      (link m s M).Good v := by
    refine pair_ok (bounded_ok v.1 slots) (table_ok _ _ dim fun z hz => integer_ok _ (h z ?_))
    exact List.mem_flatMap.mpr ⟨a,ha,List.mem_flatMap.mpr ⟨r,hr,List.mem_flatMap.mpr ⟨v,hv,hz⟩⟩⟩
  dsimp only [line]
  apply via_ok
  · exact (pair_ok (per _ List.mem_cons_self)
    (many_ok _ _ (r.fit.trans fan) (fun v hv => per v (List.mem_cons_of_mem _ hv))))
  simp only [dite_eq_left r.fit]

def rational (M : ℕ) : Writer ℚ (width M + width M) :=
  ((integer M).pair (integer M)).via (fun q => (q.num,(q.den:ℤ))) fun z =>
    some ((z.1 : ℚ)/(z.2 : ℚ))

theorem rational_ok (q : ℚ) (num : q.num.natAbs ≤ 2^(M*M+M))
    (den : (q.den:ℤ).natAbs ≤ 2^(M*M+M)) : (rational M).Good q := by
  refine via_ok _ _ _ _ (pair_ok (integer_ok _ num) (integer_ok _ den)) ?_
  simp [Rat.num_div_den]

def maskFee (M : ℕ) :=
  width M + (width M + (width M + (repeatFee M (width M+width M)+repeatFee M 1)))

def mask (s M : ℕ) : Writer (Mask s) (maskFee M) :=
  let a := variableNat M
  (a.pair (a.pair (a.pair (((rational M).tabular s M).pair (flag.many M))))).via
    (fun b => (b.lo,b.hi,b.τ,b.grade,b.ticks)) fun z =>
      if h : 0 < z.2.2.1 then some ⟨z.1,z.2.1,z.2.2.1,h,z.2.2.2.1,z.2.2.2.2⟩ else none

structure Bounded (b : Mask s) (M : ℕ) : Prop where
  lo : b.lo ≤ M+1
  hi : b.hi ≤ M
  wt : b.τ ≤ M
  tick : b.ticks.length ≤ M

theorem masks_ok (bs : List (Mask s)) (count : bs.length ≤ M) (slots : s ≤ M)
    (h : ∀ b ∈ bs, Bounded b M)
    (bits : ∀ z ∈ Payload.grades bs, z.natAbs ≤ 2^(M*M+M)) :
    ((mask s M).many M).Good bs := by
  apply many_ok _ _ count
  intro b hb
  obtain ⟨lo,hi,wt,tick⟩ := h b hb
  have grades : ((rational M).tabular s M).Good b.grade := by
    refine table_ok _ _ slots (fun q hq => ?_)
    have single (z : ℤ) (hz : z ∈ [q.num,(q.den:ℤ)]) := bits z
      (List.mem_flatMap.mpr ⟨b,hb,List.mem_flatMap.mpr ⟨q,hq,hz⟩⟩)
    exact rational_ok _ (single _ List.mem_cons_self) (single _ (by simp))
  dsimp only [mask]
  apply via_ok
  · exact (pair_ok (nat_ok (M:=M) b.lo (by omega))
    (pair_ok (nat_ok (M:=M) b.hi (by omega)) (pair_ok (nat_ok (M:=M) b.τ (by omega))
    (pair_ok grades (many_ok _ _ tick (fun a _ => flag_ok a))))))
  simp only [dite_eq_left b.positive]

end ThinMatmul.BudgetTransfer.Flat.Writing
