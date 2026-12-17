import KernelCostValues
/-! Physical copy kernels: the transport is an ordered scan of n
candidate pivots. On a failed equality test the visit cost of the
incoming coefficient remains charged, including for a zero output. -/
set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace ThinMatmul.IntegralAlgebra.Modular.Charge
open ReaderSwap MultiTensor PackedBranch.Parallel
variable {m n v w L b : ℕ} {s : Bool} {hm : 0 < m}

def absent {x : K hm} (h : Ticket b x) : Ticket (b+1) (0 : K hm) :=
  ⟨h.ops + 1,Nat.succ_le_succ h.paid,Raw.zero _,by obtain ⟨_,u⟩ := h.trace;exact ⟨_,u.erase⟩⟩

def timesDelta {I : Type} [DecidableEq I] {x : K hm} (h : Ticket b x) (i j : I) :
    Ticket (b+1) (x * delta i j) := by
  unfold delta
  split
  · rw [Lean.Grind.Semiring.mul_one]; exact h.tick 1
  · rw [Lean.Grind.Semiring.mul_zero]; exact absent h

def atTransport {I : Type} [DecidableEq I] {x : K hm} (h : Ticket b x)
    (src dst : Fin n → I) (inj : Function.Injective dst) (i j : I) :
    Ticket (b+1+(4*n+2)) (x * transport src dst (delta i) j) := by
  cases hit : (List.finRange n).find? (fun i => decide (dst i = j)) with
  | some k =>
    have e : dst k = j := of_decide_eq_true
      (List.find?_some (p:=fun i => decide (dst i = j)) hit)
    subst j
    rw [transport_at _ _ (fun _ _ => @inj _ _)]
    exact (timesDelta h _ _).tick (4*n+2)
  | none =>
    have e (j' : Fin n) : dst j' ≠ j := by
      have := List.find?_eq_none.mp hit j' (List.mem_finRange _)
      simpa using this
    rw [transport_off _ _ _ _ e,Lean.Grind.Semiring.mul_zero]
    exact (absent h).tick (4*n+2)

def inner (n b : ℕ) := b+b+4*n+12

def inputClass (hn : 0 < n) {x : K hm} (h : Ticket b x) (i j : Copy s n) :
    Ticket (inner n b) (x * classInput hn (delta i) j) := by
  cases s with
  | false => exact ((timesDelta h _ _).tick 2).weaken (by unfold inner;omega)
  | true =>
    rw [classInput,Lean.Grind.Semiring.left_distrib]
    exact (((timesDelta h _ _).add (atTransport h _ _ (fun _ _ => low_inj hn) _ _)).tick 3).weaken
      (by unfold inner;omega)

def outputClass (hn : 0 < n) {x : K hm} (h : Ticket b x) (i j : Copy s n) :
    Ticket (inner n b) (x * classOutput hn (delta i) j) := by
  cases s with
  | false => exact ((timesDelta h _ _).tick 2).weaken (by unfold inner;omega)
  | true =>
    simp only [classOutput,Lean.Grind.Ring.sub_eq_add_neg,Lean.Grind.Semiring.left_distrib,
      Lean.Grind.Ring.mul_neg]
    exact (((timesDelta h _ _).add (atTransport h (ReaderSwap.low hn)
      (pivot (second:=true) hn) (fun _ _ => pivot_inj hn) i j).neg).tick 3).weaken
      (by unfold inner; omega)

def columnPrice (s : Bool) (n b : ℕ) := (n+1)*p s n*(inner n b+2)+1+1+12

def columnBound (hn : 0 < n) (ready : Ready s n v) (crop : v ≤ w)
    (F : Copy s n → Copy s n → K hm) (W : Cell (n+1) (p s n) L → K hm)
    (h : ∀ i, Ticket b (W i))
    (small : ∀ {x}, Ticket b x → ∀ i j, Ticket (inner n b) (x * F i j))
    (j : Fin v) (k : Fin L) (z : Digit s n × Fin w) :
    Ticket (columnPrice s n b) (column hn ready crop F W j k z) := by
  by_cases lt : z.2.val < v
  · let i : Fin v := ⟨_,lt⟩
    have eq : (z.1,Fin.castLE crop i) = z := rfl
    have h₁ := column_at hn ready crop F W j k
      (coordinate hn (ReaderSwap.route hn ready (z.1,i)).1,(ReaderSwap.route hn ready (z.1,i)).2)
    rw [unrouted_eq,eq] at h₁
    rw [h₁,columnPrice]
    refine Ticket.tick ?_ 12
    apply timesDelta
    have len : (allCopies s n).length = (n+1)*p s n := by
      simp [allCopies,PackedDigit.cross_length]
    rw [← len]
    apply sumCalls
    exact fun _ => small (h _) _ _
  rw [column_tail _ _ _ _ _ _ _ _ (Nat.le_of_not_gt lt)]
  exact (Ticket.zero.tick 2).weaken (by unfold columnPrice;omega)

end ThinMatmul.IntegralAlgebra.Modular.Charge
