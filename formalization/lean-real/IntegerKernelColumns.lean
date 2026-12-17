import IntegerKernelValues
import RouteColumns
set_option autoImplicit false
set_option maxHeartbeats 1000000
set_option maxRecDepth 4200
namespace ThinMatmul.IntegralAlgebra.Modular
open ReaderSwap MultiTensor PackedBranch.Parallel
section
variable {m n v w L b : ℕ} {s : Bool} {hm : 0 < m}

def timesDelta {I : Type} [DecidableEq I] {x : K hm} (h : Raw b x) (i j : I) :
    Raw b (x * delta i j) := by
  unfold delta
  split
  · rw [Lean.Grind.Semiring.mul_one]; exact h
  · rw [Lean.Grind.Semiring.mul_zero]; exact Raw.zero _

def atTransport {I : Type} [DecidableEq I] {x : K hm} (h : Raw b x)
    (src dst : Fin n → I) (inj : Function.Injective dst) (i j : I) :
    Raw b (x * transport src dst (delta i) j) := by
  cases hit : (List.finRange n).find? (fun i => decide (dst i = j)) with
  | some k =>
    have e : dst k = j := of_decide_eq_true
      (List.find?_some (p:=fun i => decide (dst i = j)) hit)
    subst j
    rw [transport_at _ _ (fun _ _ => @inj _ _)]
    exact timesDelta h _ _
  | none =>
    have e (j' : Fin n) : dst j' ≠ j := by
      have := List.find?_eq_none.mp hit j' (List.mem_finRange _)
      simpa using this
    rw [transport_off _ _ _ _ e,Lean.Grind.Semiring.mul_zero]
    exact Raw.zero _

def inputClass (hn : 0 < n) {x : K hm} (h : Raw b x) (i j : Copy s n) :
    Raw (b+b) (x * classInput hn (delta i) j) := by
  cases s with
  | false => exact (timesDelta h _ _).weaken (by omega)
  | true =>
    rw [classInput,Lean.Grind.Semiring.left_distrib]
    exact (timesDelta h _ _).add (atTransport h _ _ (fun _ _ => low_inj hn) _ _)

def outputClass (hn : 0 < n) {x : K hm} (h : Raw b x) (i j : Copy s n) :
    Raw (b+b) (x * classOutput hn (delta i) j) := by
  cases s with
  | false => exact (timesDelta h _ _).weaken (by omega)
  | true =>
    simp only [classOutput,Lean.Grind.Ring.sub_eq_add_neg,Lean.Grind.Semiring.left_distrib,
      Lean.Grind.Ring.mul_neg]
    exact (timesDelta h _ _).add (atTransport h (ReaderSwap.low hn) (pivot (second:=true) hn) (fun _ _ => pivot_inj hn) i j).neg

def kernelPrice (s : Bool) (n b : ℕ) := (n+1)*p s n*(b+b)

def columnBound (hn : 0 < n) (ready : Ready s n v) (crop : v ≤ w)
    (F : Copy s n → Copy s n → K hm) (W : Cell (n+1) (p s n) L → K hm)
    (h : ∀ i, Raw b (W i))
    (small : ∀ {x}, Raw b x → ∀ i j, Raw (b+b) (x * F i j))
    (j : Fin v) (k : Fin L) (z : Digit s n × Fin w) :
    Raw (kernelPrice s n b) (column hn ready crop F W j k z) := by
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
    rw [kernelPrice,← len]
    apply sumRaw
    exact fun _ => small (h _) _ _
  rw [column_tail _ _ _ _ _ _ _ _ (Nat.le_of_not_gt lt)]
  exact Raw.zero _

end
end ThinMatmul.IntegralAlgebra.Modular
