import GradeWindowRun

/-! Bound the denominator by the number of physical slots. Even after
adding passive coordinates, each tuple has its own address. -/
set_option autoImplicit false
set_option maxHeartbeats 1000000
set_option maxRecDepth 6200
namespace ThinMatmul.IntegralAlgebra.Initial.Replay.GradeMeter
open BlockVariance

open Cascade.Compile (Poly)
open WindowPower SpareCopies
variable {X J I S : Type} {n h r : ℕ} {ms : List Move}

theorem word_poly {f g : ℕ → ℕ} (a : Poly f) (b : Poly g) :
    Poly (fun N => word (f N) (g N)) := by
  obtain ⟨k,hk⟩ := (((a.add b).add (Poly.constant 8)).power 2)
  exact ⟨k,fun N => (Nat.pow_le_pow_left
    (Nat.add_le_add_right (Nat.add_le_add (Nat.log2_le_self _) (Nat.log2_le_self _)) _) 2).trans (hk N)⟩

theorem row_poly {f : ℕ → ℕ} (a : Poly f) : Poly (fun N => rowFee (f N)) := by
  have v := ((Poly.constant 2).mul a).add (Poly.constant 1)
  have k := ((Poly.constant 1).add ((Poly.constant 16).mul a)).mul (word_poly v v)
  have j := (a.add a).add (a.mul a)
  have p : Poly (fun N => oneDigit (f N)) :=
    (k.add k).add ((Poly.constant 24).mul (word_poly j j))
  exact ((center_poly a).add ((p.add p).add (p.add p))).add
    (((((Poly.constant 8).mul a).add a).add (Poly.constant 1)).mul (word_poly (a.mul a) a))

theorem tuple_room (s : Schedule S) (e : (Tuple ms × J) ≃ X)
    (p : Carrier (h+1) r (I × X) ↪ S) (z : Carrier (h+1) r (I × X)) :
    (tuples ms).size ≤ s.size := by
  let f := fun t : Tuple ms => p (z.1,z.2.1,e (t,(e.symm z.2.2).2))
  have inj : Function.Injective f := by
    intro i j eq
    have v := congrArg (fun w => (e.symm w.2.2).1) (p.injective eq)
    simpa only [Equiv.symm_apply_apply] using v
  have nd := (tuples_nd ms).map inj
  have sub : (tuples ms).entries.map f ⊆ s.entries := fun x _ => s.covers x
  simpa only [Schedule.size,List.length_map] using List.Nodup.length_le_of_subset nd sub

end ThinMatmul.IntegralAlgebra.Initial.Replay.GradeMeter
