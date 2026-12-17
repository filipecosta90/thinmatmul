import PlaceWireOrderAt

/-! Physical points can be enumerated without evaluating the
proof-oriented binomial recursions in the phantom grid dimensions. -/
set_option autoImplicit false
set_option maxHeartbeats 600000
set_option maxRecDepth 6400
namespace ThinMatmul.ChainRows.Prefix.HistoryCost.WireCost
open IntegralAlgebra.ColumnX (grid)
open PackedHistory (Batch History)
open PackedRestriction (points Eval)
open PackedDigit (cross cross_length)
open SingleRun (radix)
open Population (ell)
open ThinMatmul.ChainRows.Prefix.HistoryCost.Mask (inputWidth sliceFee)
open Cascade.Compile (Poly)
variable {n d W I S N : ℕ} {l : List Batch}

variable {P : ℕ → ℕ}
def castRows {r : ℕ} (v : Invoice ℕ) (h : v.value = r) : List (Fin r) :=
  h ▸ List.finRange v.value

theorem castRows_eq {r : ℕ} (v : Invoice ℕ) (h : v.value = r) :
    castRows v h = List.finRange r := by subst r;rfl

def grow (f : ℕ → Invoice ℕ) (e : ∀ i, (f i).value = P i) :
    (d : ℕ) → Invoice (List (Eval P d))
  | 0 => ⟨[()],4⟩
  | d+1 =>
    let p := f d
    let u := grow f e d
    ⟨cross u.value (castRows p (e d)), u.bits+p.bits+expandFee u.value.length p.value⟩

theorem grow_ok (f : ℕ → Invoice ℕ) (e : ∀ i, (f i).value = P i) (d : ℕ) :
    (grow f e d).value = points P d := by
  induction d with
  | zero => rfl
  | succ d ih => simp only [grow,points,ih,castRows_eq]

theorem grow_cost (f : ℕ → Invoice ℕ) (e : ∀ i, (f i).value = P i)
    (c : ∀ i, (f i).bits ≤ N) (p : 0 < (points P d).length)
    (h : (points P d).length ≤ W) :
    (grow f e d).bits ≤ 4+d*(N+expandMax W) := by
  induction d with
  | zero => simp [grow]
  | succ d ih =>
    rw [points,cross_length,List.length_finRange] at p h
    have a₀ := ih (Nat.pos_of_mul_pos_right p)
      ((Nat.le_mul_of_pos_right _ (Nat.pos_of_mul_pos_left p)).trans h)
    simp only [grow,grow_ok,e,Nat.succ_mul d]
    have k := expand_le p h
    have cf := c d
    omega

end ThinMatmul.ChainRows.Prefix.HistoryCost.WireCost
