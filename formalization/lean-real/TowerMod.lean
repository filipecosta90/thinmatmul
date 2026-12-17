import TowerDigit

/-! Coordinate representatives in the integral Fourier algebra modulo q.
The construction is valid for all positive moduli, without primality
assumptions, and arbitrary heights of the source expression. -/
set_option autoImplicit false
set_option maxHeartbeats 700000
namespace ThinMatmul.IntegralAlgebra.Modular
open Fourier (Order rank)
open SmoothOrders (orders)
open ScanCircuit (sumOn)
attribute [local instance] Lean.Grind.Semiring.natCast
variable {M : ℕ}

/-- The dual-basis property is proved for this tower. It is stronger
than the expansion field of a generic coordinate system. -/
theorem basis_delta (l : List Order) (i j : Fin (rank l)) :
    (A l).D.coord i ((A l).D.base j) = if i = j then 1 else 0 := by
  induction l with
  | nil =>
    have e : i = j := Subsingleton.elim (α:=Fin 1) i j
    rw [ite_eq_left e]
    rfl
  | cons q l ih =>
    let D := (A l).D
    let r := Remainder q l
    let i₁ : Fin r.degree := Copies.major D.pos i
    let i₂ := Copies.minor D.pos i
    let j₁ : Fin r.degree := Copies.major D.pos j
    let j₂ := Copies.minor D.pos j
    change D.coord i₂ (r.coordinates.coord i₁
      (r.X^j₁.val * r.coordinates.embed (D.base j₂))) = _
    erw [r.coordinates.linear,Digits.reduce D i₂ q i₁ j₁.val (D.base j₂)]
    have cap : j₁.val < q.degree := j₁.isLt
    have short := cap.trans_le q.degree_le
    have part : (i₁ = j₁ ∧ i₂ = j₂) ↔ i = j := by
      refine ⟨fun h => ?_,fun e => by subst j; exact ⟨rfl,rfl⟩⟩
      exact (Copies.join_split D.pos i).symm.trans
        ((congrArg₂ Copies.combine h.1 h.2).trans (Copies.join_split D.pos j))
    change _ * (A l).D.coord i₂ ((A l).D.base j₂) = _
    rw [ih,Digits.signed,Nat.mod_eq_of_lt short,ite_eq_left cap]
    simp only [← part]
    by_cases a : i₁ = j₁
    · simp [a]
    · simp [a,show j₁.val ≠ i₁.val from fun e => a (Fin.ext e.symm)]

def restore (M : ℕ) (w : Fin (rank (orders M)) → ℤ) : E M :=
  let D := (tower M).D
  sumOn (List.finRange _) fun i => D.base i * D.embed (w i)

theorem coord_restore (w : Fin (rank (orders M)) → ℤ) (i : Fin (rank (orders M))) :
    (tower M).D.coord i (restore M w) = w i := by
  let D := (tower M).D
  dsimp only [restore]
  rw [D.sum]
  change Panel.total (List.finRange _) (fun j => D.coord i (D.base j * D.embed (w j))) = _
  simp only [D.linear]
  change Panel.total (List.finRange _) (fun j =>
    (A (orders M)).D.coord i ((A (orders M)).D.base j) * w j) = _
  refine Eq.trans ?_ ((Panel.total_delta _ (List.nodup_finRange _) i (w i)).trans
    (ite_eq_left (List.mem_finRange i)))
  apply Panel.total_congr
  intro j _
  rw [basis_delta]
  split
  · subst j; simp
  · simp

def rep (q : ℕ) (x : E M) : E M :=
  restore M (fun i => (tower M).D.coord i x % (q:ℤ))

theorem coord_rep (q : ℕ) (x : E M) (i : Fin (rank (orders M))) :
    (tower M).D.coord i (rep q x) = (tower M).D.coord i x % (q:ℤ) :=
  coord_restore _ i

theorem bounded {q : ℕ} (hq : 0 < q) (x : E M) (i : Fin (rank (orders M))) :
    0 ≤ (tower M).D.coord i (rep q x) ∧ (tower M).D.coord i (rep q x) < (q:ℤ) := by
  rw [coord_rep]
  exact ⟨Int.emod_nonneg _ (by omega),Int.emod_lt_of_pos _ (by omega)⟩

theorem coord_sub (i : Fin (rank (orders M))) (x y : E M) :
    (tower M).D.coord i (x-y) = (tower M).D.coord i x - (tower M).D.coord i y := by
  rw [Lean.Grind.Ring.sub_eq_add_neg,(tower M).D.add,coord_neg,sub_eq_add_neg]

theorem coord_scalar (i : Fin (rank (orders M))) (q : ℕ) (x : E M) :
    (tower M).D.coord i ((q:E M)*x) = (q:ℤ)*(tower M).D.coord i x := by
  rw [Lean.Grind.CommSemiring.mul_comm,← (tower M).D.embed_nat,(tower M).D.linear,mul_comm]

theorem congruent (q : ℕ) (x : E M) : ∃ z : E M, x - rep q x = (q : E M)*z := by
  refine ⟨restore M (fun i => (tower M).D.coord i x / (q:ℤ)),(tower M).D.ext ?_⟩
  intro i
  rw [coord_sub,coord_rep,coord_scalar,coord_restore]
  have := Int.emod_add_mul_ediv ((tower M).D.coord i x) (q:ℤ)
  omega

theorem rep_eq {q : ℕ} {x y z : E M} (eq : x-y = (q:E M)*z) :
    rep q x = rep q y := by
  apply (tower M).D.ext
  intro i
  rw [coord_rep,coord_rep]
  have h := congrArg ((tower M).D.coord i) eq
  rw [coord_sub,coord_scalar] at h
  rw [show (tower M).D.coord i x = (tower M).D.coord i y + (q:ℤ)*(tower M).D.coord i z
      by omega,Int.add_mul_emod_self_left]

theorem rep_rep (q : ℕ) (x : E M) : rep q (rep q x) = rep q x := by
  obtain ⟨z,h⟩ := congruent q x
  exact (rep_eq h).symm

theorem rep_add (q : ℕ) (x y : E M) : rep q (rep q x + rep q y) = rep q (x+y) := by
  obtain ⟨u,h⟩ := congruent q x
  obtain ⟨v,g⟩ := congruent q y
  symm
  exact rep_eq (z:=u+v) (by grind)

theorem rep_neg (q : ℕ) (x : E M) : rep q (-rep q x) = rep q (-x) := by
  obtain ⟨u,h⟩ := congruent q x
  symm
  exact rep_eq (z:=-u) (by grind)

theorem rep_mul (q : ℕ) (x y : E M) : rep q (rep q x * rep q y) = rep q (x*y) := by
  obtain ⟨u,h⟩ := congruent q x
  obtain ⟨v,g⟩ := congruent q y
  symm
  exact rep_eq (z:=u*y+rep q x*v) (by grind)

end ThinMatmul.IntegralAlgebra.Modular
