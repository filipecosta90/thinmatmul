import MeshSpectral

/-! Select the actual root and column entries of the executable engine.
The same table works for each of the three legs and supplies every
endpoint of a short column, including the scalar and zero entries. -/
set_option autoImplicit false
set_option maxHeartbeats 1600000
set_option maxRecDepth 6300
set_option cleanup.letToHave false
namespace ThinMatmul.Aspect.Mesh.Trace
open Scale IntegralAlgebra SmoothOrders
open MultiState (Shape Leg)
open IntegralLayers (Coeff)
open BudgetTransfer.AlgebraDots (coordinates)
open BodyColumns (power inv)
open SingleRun (columns radix)
attribute [local instance] Lean.Grind.Semiring.natCast
variable {m n p H N : ℕ} {gs : SingleRun.Lists} {w : needed n gs → ℕ}

def idx (N t a e : ℕ) : Key N :=
  (⟨min N t,Nat.lt_succ_of_le (min_le_left ..)⟩,
    ⟨min N a,Nat.lt_succ_of_le (min_le_left ..)⟩,
    ⟨min (N*N) e,Nat.lt_succ_of_le (min_le_left ..)⟩)

def lookup (hm : 0 < m) (sm : m ≤ N) (t a e : ℕ) :=
  (consult hm sm (idx N t a e)).map (fun z => z.2.1)

theorem lookup_entry (hm : 0 < m) (sm : m ≤ N) (t a e : ℕ)
    (ht : t ≤ N) (ha : a ≤ N) (he : e ≤ N*N) :
    lookup hm sm t a e = some (coordinates (tower m).D (coefficient hm t a e)) := by
  simp only [lookup,consult_ok,Option.map_some,query_ok,idx,min_eq_right ht,min_eq_right ha,
    min_eq_right he]

variable (R : Reserved n H (lengthAt n gs) p m w)
def rootLookup (sm : m ≤ N) (s : Shape) (leg : Leg) (j k : Fin (capacity n)) :=
  let t := paddedAt w (2^(n+1))
  if j.val < t then
    if leg = s.output then
      if h : k.val < t then lookup R.1 sm t (m/t) ((Fourier.J (⟨k.val,h⟩ : Fin t)).val*j.val)
      else lookup R.1 sm 0 0 0
    else lookup R.1 sm t m (j.val*k.val)
  else lookup R.1 sm 0 0 0

theorem lookup_zero (hm : 0 < m) (sm : m ≤ N) :
    lookup hm sm 0 0 0 = some (coordinates (tower m).D (0:E m)) := by
  rw [lookup_entry _ _ _ _ _ (Nat.zero_le _) (Nat.zero_le _) (Nat.zero_le _)]
  simp only [coefficient,Lean.Grind.Semiring.natCast_zero,Lean.Grind.Semiring.zero_mul]

theorem lookup_root (sm : m ≤ N) (cap : capacity n ≤ N) (s : Shape) (leg : Leg)
    (j k : Fin (capacity n)) :
    rootLookup R sm s leg j k =
      some (coordinates (tower m).D (Engine.activeEntry R s leg j k).cleared) := by
  let t := paddedAt w (2^(n+1))
  have h := cap_order R (t:=2^(n+1)) (.inl (by simp [needed]))
  have pos : 0 < t := (Nat.two_pow_pos _).trans_le h.1
  have small : t ≤ N := (Nat.le_of_dvd R.1 h.2.2).trans sm
  have parts : compactParts R.1 t = Engine.activeParts R := by
    rw [compactParts,dite_eq_left (And.intro pos h.2.2)]
    rfl
  simp only [rootLookup,Engine.activeEntry]
  split
  · split
    · split
      · rename_i hk
        rw [lookup_entry _ _ _ _ _ small ((Nat.div_le_self _ _).trans sm)
          (Nat.mul_le_mul ((Fourier.J (⟨k.val,hk⟩ : Fin t)).isLt.le.trans small)
            (j.isLt.le.trans cap))]
        simp only [coefficient,parts,Coeff.times,BodyColumns.inv,power,Coeff.integral,
          Lean.Grind.Semiring.pow_zero,Lean.Grind.Semiring.one_mul]
      · simp only [lookup_zero,Coeff.integral,Lean.Grind.Semiring.mul_zero]
    · rw [lookup_entry _ _ _ _ _ small sm (Nat.mul_le_mul (j.isLt.le.trans cap)
        (k.isLt.le.trans cap))]
      simp only [coefficient,parts,Coeff.raise,power,Coeff.integral, Nat.sub_zero,
        Lean.Grind.Semiring.pow_zero,Lean.Grind.Semiring.pow_one,Lean.Grind.Semiring.one_mul]
  simp only [lookup_zero,Coeff.integral,Lean.Grind.Semiring.mul_zero]

variable {l : List PackedHistory.Batch} (hl : l ∈ gs) (a : Fin 3) (k : ℕ)
    (hk : k < columns (radix n) l)

theorem column_args :
    let t := paddedAt w (SingleRun.out n l a k)
    t ≤ m ∧ compactParts R.1 t = (Engine.actualDigits R hl a k hk).val := by
  have h := cap_order R (t:=SingleRun.out n l a k) (by
    by_cases e : SingleRun.out n l a k = 1
    · exact .inr e
    · exact .inl (by simp [needed,e,call_length hl a hk]))
  have pos : 0 < paddedAt w (SingleRun.out n l a k) := by
    obtain ⟨u,v⟩ := SingleRun.positive n l a k
    exact lt_of_lt_of_le (by unfold SingleRun.out PackedRestriction.plus;omega) h.1
  refine ⟨Nat.le_of_dvd R.1 h.2.2,?_⟩
  rw [compactParts,dite_eq_left (And.intro pos h.2.2)]
  rfl

theorem lookup_columns (sm : m ≤ N) :
    let t := paddedAt w (SingleRun.out n l a k)
    let u := (Engine.actualDigits R hl a k hk).val
    ∀ i j : Fin t,
    lookup R.1 sm t 1 (j.val*i.val) =
      some (coordinates (tower m).D (power R.1 u (j.val*i.val)).cleared) ∧
    lookup R.1 sm t (m/t) ((Fourier.J i).val*j.val) =
      some (coordinates (tower m).D
        (((BodyColumns.inv R.1 t).times (power R.1 u ((Fourier.J i).val*j.val))).cleared)) := by
  intro t u i j
  obtain ⟨small,eq⟩ := column_args R hl a k hk
  have cap : t ≤ N := small.trans sm
  change compactParts R.1 t = _ at eq
  constructor
  · rw [lookup_entry _ _ _ _ _ cap (R.1.trans_le sm)
      (Nat.mul_le_mul (j.isLt.le.trans cap) (i.isLt.le.trans cap))]
    simp only [coefficient,u,eq,power,Coeff.integral,Lean.Grind.Semiring.natCast_one,
      Lean.Grind.Semiring.pow_zero,Lean.Grind.Semiring.one_mul]
  rw [lookup_entry _ _ _ _ _ cap ((Nat.div_le_self _ _).trans sm)
    (Nat.mul_le_mul ((Fourier.J i).isLt.le.trans cap) (j.isLt.le.trans cap))]
  simp only [coefficient,u,eq,Coeff.times,BodyColumns.inv,power,Coeff.integral,
    Lean.Grind.Semiring.pow_zero,Lean.Grind.Semiring.one_mul]

end ThinMatmul.Aspect.Mesh.Trace
