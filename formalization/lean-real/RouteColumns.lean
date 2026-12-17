import RouteValues

/-! The repetition and the change of basis in a physical column. A
parent coefficient is zero in the cropped tail. Elsewhere the change
of basis reads at most two old coefficients per summand. -/
namespace ThinMatmul.IntegralAlgebra.VectorBranch.Routed
open ReaderSwap MultiTensor PackedBranch.Parallel
open scoped Classical
noncomputable section
variable {m n v w L b : ℕ} {s : Bool} {hm : 0 < m}

theorem timesDelta {I : Type} [DecidableEq I] {x : K hm} (h : Bound b x) (i j : I) :
    Bound b (x * delta i j) := by
  unfold delta
  split
  · rw [Lean.Grind.Semiring.mul_one]; exact h
  · rw [Lean.Grind.Semiring.mul_zero]; exact Bound.zero _

theorem atTransport {I : Type} [DecidableEq I] {x : K hm} (h : Bound b x)
    (src dst : Fin n → I) (inj : Function.Injective dst) (i j : I) :
    Bound b (x * transport src dst (delta i) j) := by
  by_cases hit : ∃ k, dst k = j
  · obtain ⟨k,rfl⟩ := hit
    rw [transport_at _ _ (fun _ _ => @inj _ _)]
    exact timesDelta h _ _
  rw [transport_off _ _ _ _ (fun k e => hit ⟨k,e⟩),Lean.Grind.Semiring.mul_zero]
  exact Bound.zero _

theorem inputClass (hn : 0 < n) {x : K hm} (h : Bound b x) (i j : Copy s n) :
    Bound (b+b) (x * classInput hn (delta i) j) := by
  cases s with
  | false => exact (timesDelta h _ _).weaken (by omega)
  | true =>
    rw [classInput,Lean.Grind.Semiring.left_distrib]
    exact (timesDelta h _ _).add (atTransport h _ _ (fun _ _ => low_inj hn) _ _)

theorem outputClass (hn : 0 < n) {x : K hm} (h : Bound b x) (i j : Copy s n) :
    Bound (b+b) (x * classOutput hn (delta i) j) := by
  cases s with
  | false => exact (timesDelta h _ _).weaken (by omega)
  | true =>
    simp only [classOutput,Lean.Grind.Ring.sub_eq_add_neg,Lean.Grind.Semiring.left_distrib,
      Lean.Grind.Ring.mul_neg]
    exact (timesDelta h _ _).add (atTransport h (ReaderSwap.low hn) (pivot (second:=true) hn) (fun _ _ => pivot_inj hn) i j).neg

def price (s : Bool) (n b : ℕ) := (n+1)*p s n*(b+b)

theorem columnBound (hn : 0 < n) (ready : Ready s n v) (crop : v ≤ w)
    (F : Copy s n → Copy s n → K hm) (W : Cell (n+1) (p s n) L → K hm)
    (h : ∀ i, Bound b (W i))
    (small : ∀ {x}, Bound b x → ∀ i j, Bound (b+b) (x * F i j))
    (j : Fin v) (k : Fin L) (z : Digit s n × Fin w) :
    Bound (price s n b) (column hn ready crop F W j k z) := by
  by_cases lt : z.2.val < v
  · let i : Fin v := ⟨_,lt⟩
    have eq : (z.1,Fin.castLE crop i) = z := rfl
    have h₁ := column_at hn ready crop F W j k
      (coordinate hn (ReaderSwap.route hn ready (z.1,i)).1,(ReaderSwap.route hn ready (z.1,i)).2)
    rw [unrouted_eq,eq] at h₁
    rw [h₁]
    apply timesDelta
    have len : (allCopies s n).length = (n+1)*p s n := by
      simp [allCopies,PackedDigit.cross_length]
    rw [price,← len]
    apply sumBound
    exact fun _ => small (h _) _ _
  rw [column_tail _ _ _ _ _ _ _ _ (Nat.le_of_not_gt lt)]
  exact Bound.zero _

end
end ThinMatmul.IntegralAlgebra.VectorBranch.Routed
