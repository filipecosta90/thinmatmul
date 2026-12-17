import ThinMatmul.WindowResetSupport
import ThinMatmul.ReaderPolicyRoomPartitionBlock

/-!
# Tensor inputs on valid window coordinates

This proof applies to an arbitrary array, including correlations
between the t factors and between their copy digits.
-/
namespace ThinMatmul.ReaderPolicy.WindowData
open Lean.Grind Std WindowPower SpareCopies
universe u v
variable {K : Type u} [CommRing K] {A : Type v} [Field A] [LE A] [LT A]
    [LawfulOrderLT A] [IsLinearOrder A] [OrderedRing A] {N r : Nat} {S : Type}
    {g : S → A} (ws : Windows K N r g) (h : Nat)

def live : (t : Nat) → Tuple (Carrier h r S) t → Prop
  | 0, _ => True
  | t+1, z => allowed ws z.1.2 ∧ live t z.2

private theorem zero_tensor (t : Nat) :
    power (Carrier.copies h r (Reset.original (ws.map reset))) t (fun _ => 0) = fun _ => 0 := by
  induction t with
  | zero => rfl
  | succ t ih =>
    funext z
    rw [power]; unfold kron
    simp only [ih,Carrier.copies,zeros]

theorem tensor (ind : independent ws) (t : Nat) (v : Tuple (Carrier h r S) t → K)
    (ok : ∀ z, v z ≠ 0 → live ws h t z) :
    power (Carrier.copies h r (Reset.original (ws.map reset))) t v =
      power (Carrier.copies h r (totalMap ws)) t v := by
  induction t with
  | zero => rfl
  | succ t ih =>
    let F := Carrier.copies h r (Reset.original (ws.map reset))
    have each (s : Carrier h r S) := ih (fun j => v (s,j)) (fun j ne => (ok (s,j) ne).2)
    funext z
    rw [power,power]; unfold kron
    simp only [← each]
    let u := fun i => power F t (fun j => v ((z.1.1,i),j)) z.2
    have val : ∀ i, u i ≠ 0 → allowed ws i := by
      intro i ne
      by_cases hit : ∃ j, v ((z.1.1,i),j) ≠ 0
      · obtain ⟨j,hj⟩ := hit
        exact (ok _ hj).1
      have eq : (fun j => v ((z.1.1,i),j)) = fun _ => 0 :=
        funext fun j => Classical.byContradiction fun nz => hit ⟨j,nz⟩
      exact False.elim (ne (by unfold u F; rw [eq,zero_tensor]))
    exact congrFun (compose ws u (legal_of_initial ws ind u val)) z.1.2

end ThinMatmul.ReaderPolicy.WindowData
