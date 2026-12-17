import SectionThreeList
import OneGridFormula

/-! The polynomial expansion as a grouped formula with scalar coefficients.
A wire chooses a path and two degrees. The third degree is forced, so
the wire count agrees exactly with the coefficient count. -/
set_option autoImplicit false
set_option maxHeartbeats 900000
set_option maxRecDepth 6000
namespace ThinMatmul.SectionThree.Expansion
open Polynomial Finset SharedScan ScanCircuit
open FiniteFormula (Grid grid grid_nd)
noncomputable section
open scoped Classical
variable {K : Type} [Field K] {a b k d m R H g q : ℕ} {p : Powered K b k R H}

def digits (d b : ℕ) : Word d b ≃ Fin (b^d) :=
  Fintype.equivFinOfCardEq (by simp [Word])

def coords (d : ℕ) (u : Fin a × Fin b ≃ Fin m) : Word d m ≃ Grid (a^d) (b^d) :=
  (pairWords u).symm.trans ((digits d a).prodCongr (digits d b))

theorem coords_pair (u : Fin a × Fin b ≃ Fin m) (i : Word d a) (j : Word d b) :
    coords d u (pairWords u (i,j)) = (digits d a i,digits d b j) := by
  simp [coords]

theorem unordered {I : Type} [Fintype I] (s : Schedule I) (h : s.entries.Nodup) (x : I → K) :
    sumOn s.entries x = ∑ i, x i := by
  have all : s.entries.toFinset = univ := by ext i; simp [s.covers i]
  rw [sumOn, ← List.sum_toFinset x h, all]

def scalarRow (u : Fin a × Fin b ≃ Fin m) (M : Word d m → K[X]) (z : ℕ)
    (j : Grid (a^d) (b^d)) := (M ((coords d u).symm j)).coeff z

theorem read_row (u : Fin a × Fin b ≃ Fin m) (M : Word d m → K[X]) (z : ℕ)
    (x : Grid (a^d) (b^d) → K) :
    (sumOn (grid (a^d) (b^d)).entries (fun j => scalarRow u M z j * x j)) =
      (∑ w : Word d m, M w * C (x (coords d u w))).coeff z := by
  rw [unordered _ grid_nd, ← (coords d u).sum_comp, finsetSum_coeff]
  simp only [scalarRow, Equiv.symm_apply_apply, coeff_mul_C]

abbrev Extra (R m d g q H : ℕ) := ↥(rows R m d g q) × Fin (d*(H+H)+1)

def slot (R m d g q H : ℕ) : Extra R m d g q H ≃ Fin (extras R m d g q H) :=
  Fintype.equivFinOfCardEq (by simp only [Extra, Fintype.card_prod,Fintype.card_coe,
    Fintype.card_fin,extras])

abbrev Wire (E : Expansion p d g q) :=
  (Σ w, ↥(E.support w)) × (Σ s : ↥(range (p.h*d+1)), ↥(range (p.h*d-s.val+1)))

variable (E : Expansion p d g q)

theorem count_wires : Fintype.card E.Wire = E.terms := by
  rw [Fintype.card_prod, Fintype.card_sigma, Fintype.card_sigma]
  simp only [Fintype.card_coe, card_range, terms, size, triples]
  rw [sum_coe_sort _ (fun i => p.h*d-i+1)]

def enumeration : Schedule E.Wire := ⟨univ.toList,fun _ => by simp⟩

theorem first_degree (t : E.Wire) : t.2.1.val < d*(H+H)+1 := by
  have s := mem_range.mp t.2.1.property
  have cap : p.h*d ≤ d*(H+H) := by
    rw [mul_comm p.h]; exact Nat.mul_le_mul_left _ (p.target.trans (Nat.le_add_right ..))
  omega

abbrev Address (b R d g q H : ℕ) := FiniteFormula.Row (b^d) (extras R (b^2) d g q H)

def address (t : E.Wire) : Address b R d g q H :=
  if h : t.1.2.val ∈ rows R (b^2) d g q then
    .inr (slot R (b^2) d g q H (⟨_,h⟩,⟨_, E.first_degree t⟩))
  else .inl (coords d (squareIndex b) t.1.2.val.2.2.2)

def savedRow (e : Label R d (b^2)) (z : Word d (b^2)) :=
  ∏ i, E.bank.matrix g e.1 e.2.1 e.2.2.1 i (e.2.2.2 i) (z i)

def firstMap : Address b R d g q H → Grid (b^d) (b^d) → K
  | .inl i => fun j => if i = j then 1 else 0
  | .inr i =>
    let v := (slot R (b^2) d g q H).symm i
    scalarRow (squareIndex b) (E.savedRow v.1.val) v.2.val

def rightMap (t : E.Wire) : Grid (b^d) (k^d) → K :=
  scalarRow (columnIndex b k)
    (fun z => E.path t.1.1 t.1.2.val * ∏ i, p.Y (t.1.1 i) (z i)) t.2.2.val

/-- An entry, viewed as a constant polynomial, has no higher coefficients.
These wires have zero output weight and need no additional zero key. -/
def active (t : E.Wire) : K :=
  if t.1.2.val ∈ rows R (b^2) d g q ∨ t.2.1.val = 0 then 1 else 0

def outMap (o : Grid (b^d) (k^d)) (t : E.Wire) : K :=
  (∏ i, p.Z (columnIndex b k ((digits d b).symm o.1 i,(digits d k).symm o.2 i))
    (t.1.1 i)).coeff (p.h*d-t.2.1.val-t.2.2.val) * E.active t

def plan : OneGrid.Plan K (b^d) (b^d) (k^d) (extras R (b^2) d g q H) E.Wire where
  pool := FiniteFormula.rows _ _
  distinct := FiniteFormula.rows_nd
  wires := E.enumeration
  key := E.address
  first := E.firstMap
  right := E.rightMap
  decode := E.outMap

theorem plan_size : E.plan.wires.size = E.terms := by
  simpa only [plan, enumeration, Schedule.size, length_toList,card_univ] using E.count_wires

theorem plan_ordinary : OneGrid.Ordinary E.plan := by
  intro i x
  change sumOn (grid _ _).entries (fun j => E.firstMap (.inl i) j * x j) = _
  rw [unordered _ grid_nd]
  simp [firstMap]

theorem plan_distinct : E.plan.wires.entries.Nodup := nodup_toList _

theorem plan_pool : E.plan.pool.size = b^d * b^d + extras R (b^2) d g q H :=
  FiniteFormula.row_size

theorem plan_right (t : E.Wire) (y : Grid (b^d) (k^d) → K) :
    ScanCircuit.dot (grid _ _).entries E.plan.right t y =
      (E.path t.1.1 t.1.2.val * evaluate (fun _ => p.Y) t.1.1
        (fun z => C (y (coords d (columnIndex b k) z)))).coeff t.2.2.val := by
  unfold ScanCircuit.dot
  change sumOn (grid _ _).entries (fun j => E.rightMap t j * y j) = _
  unfold rightMap
  rw [read_row]
  simp only [evaluate, mul_sum, mul_assoc]

theorem plan_first (t : E.Wire) (x : Grid (b^d) (b^d) → K) :
    E.active t * ScanCircuit.dot (grid _ _).entries E.plan.first (E.plan.key t) x =
      (E.bank.read g t.1.2.val (fun z => C (x (coords d (squareIndex b) z)))).coeff
        t.2.1.val := by
  change E.active t * ScanCircuit.dot (grid _ _).entries E.plan.first (E.address t) x = _
  by_cases h : t.1.2.val ∈ rows R (b^2) d g q
  · rw [show E.active t = 1 by simp [active,h], one_mul]
    change sumOn (grid _ _).entries (fun j => E.firstMap (E.address t) j * x j) = _
    simp only [address,dite_eq_left h,firstMap,Equiv.symm_apply_apply]
    rw [read_row, Factors.read_eq]
    rfl
  · have entry := (E.bank.access t.1.2.val (E.allowed _ _ t.1.2.property)).resolve_right h
    rw [address, dite_eq_right h, E.plan_ordinary, entry, coeff_C]
    simp [active,h]

theorem plan_correct : E.plan.Correct := by
  intro x y o
  rw [unordered E.plan.wires E.plan_distinct]
  symm
  change sumOn (Schedule.fin (b^d)).entries _ = _
  rw [unordered _ (List.nodup_finRange _), ← (digits d b).sum_comp]
  have main := E.correct (x ∘ coords d (squareIndex b)) (y ∘ coords d (columnIndex b k))
    ((digits d b).symm o.1) ((digits d k).symm o.2)
  simp only [Function.comp_apply, coords_pair, Equiv.apply_symm_apply] at main
  refine main.trans ?_
  rw [Fintype.sum_prod_type,Fintype.sum_sigma]
  apply sum_congr rfl
  intro w _
  rw [← sum_coe_sort (E.support w)]
  apply sum_congr rfl
  intro e _
  rw [← sum_coe_sort (range (p.h*d+1)), Fintype.sum_sigma]
  apply sum_congr rfl
  intro s _
  rw [← sum_coe_sort (range (p.h*d-s.val+1))]
  apply sum_congr rfl
  intro t _
  let r : E.Wire := (⟨w,e⟩,⟨s,t⟩)
  rw [E.plan_right r]
  have a := E.plan_first r x
  dsimp only [r] at a
  rw [← a]
  change _ = E.outMap o r * _
  unfold outMap
  dsimp only [r]
  ring

end
end ThinMatmul.SectionThree.Expansion
