import TowerMod
import TowerCharge

/-! Executable vector operations modulo an arbitrary integer q. The
realization of the integral algebra is needed only for the proofs. -/
set_option autoImplicit false
set_option maxHeartbeats 700000
namespace ThinMatmul.IntegralAlgebra.Modular
open Fourier (Order rank)
open SmoothOrders (orders)
open BudgetTransfer.AlgebraDots
variable {M r : ℕ}

theorem index_value (l : List Order) : (A l).D.index.val = 0 := by
  induction l with
  | nil => rfl
  | cons q l ih =>
    change 0*rank l + (A l).D.index.val = 0
    rw [zero_mul,zero_add,ih]

theorem base_index (l : List Order) : (A l).D.base (A l).D.index = 1 := by
  induction l with
  | nil => rfl
  | cons q l ih =>
    let r := Remainder q l
    let D := (A l).D
    change r.X^((Copies.major D.pos (Copies.combine r.first D.index)).val) *
      r.coordinates.embed (D.base (Copies.minor D.pos (Copies.combine r.first D.index))) = 1
    rw [Copies.major_combine,Copies.minor_combine]
    change r.X^0 * r.coordinates.embed ((A l).D.base (A l).D.index) = 1
    rw [ih,r.coordinates.embed_one,Lean.Grind.Semiring.pow_zero,Lean.Grind.Semiring.one_mul]

theorem coord_embed (M : ℕ) (i : Fin (rank (orders M))) (a : ℤ) :
    (tower M).D.coord i ((tower M).D.embed a) = if i = (tower M).D.index then a else 0 := by
  rw [(tower M).D.coord_embed]
  have e := basis_delta (orders M) i (tower M).D.index
  have u := base_index (orders M)
  change (tower M).D.base (tower M).D.index = 1 at u
  change (tower M).D.coord i ((tower M).D.base (tower M).D.index) = _ at e
  rw [u] at e
  rw [e]
  split <;> simp

def encode (q : ℕ) (x : E M) : Row (rank (orders M)) :=
  coordinates (tower M).D (rep q x)

def scalar (r q : ℕ) (a : ℤ) : Row r :=
  save fun i => if i.val = 0 then a % (q:ℤ) else 0

def plus (q : ℕ) (u v : Row r) : Row r := save fun i => (u i + v i) % (q:ℤ)

def minus (q : ℕ) (u : Row r) : Row r := save fun i => (-u i) % (q:ℤ)

def times (q : ℕ) (T : Table r) (u v : Row r) : Row r :=
  let w := product T u v
  save fun i => w i % (q:ℤ)

theorem scalar_eq (M q : ℕ) (a : ℤ) :
    scalar (rank (orders M)) q a = encode q ((tower M).D.embed a) := by
  funext i
  have h : (tower M).D.index.val = 0 := index_value _
  simp only [scalar,save_eq,encode,coordinates,coord_rep,coord_embed,Fin.ext_iff,h]
  split <;> simp

theorem plus_eq (q : ℕ) (x y : E M) :
    plus q (encode q x) (encode q y) = encode q (x+y) := by
  funext i
  unfold encode
  rw [← rep_add q x y]
  simp only [plus,save_eq,coordinates,coord_rep,(tower M).D.add]

theorem minus_eq (q : ℕ) (x : E M) :
    minus q (encode q x) = encode q (-x) := by
  funext i
  unfold encode
  rw [← rep_neg q x]
  simp only [minus,save_eq,coordinates,coord_rep,coord_neg]

theorem times_eq (q : ℕ) (x y : E M) :
    times q (Digits.table (orders M)) (encode q x) (encode q y) = encode q (x*y) := by
  funext i
  have e : Digits.table (orders M) = constants (tower M).D := Digits.table_eq _
  unfold encode
  rw [← rep_mul q x y]
  simp only [times,save_eq,e,product_eq,coordinates,coord_rep]

theorem root_eq (q : ℕ) (p : Part M) (e : ℕ) :
    save (fun i => Digits.vector (orders M) p e i % (q:ℤ)) = encode q (root p ^ e) := by
  funext i
  simp only [save_eq,Digits.vector_eq,encode,coordinates,coord_rep]

end ThinMatmul.IntegralAlgebra.Modular
