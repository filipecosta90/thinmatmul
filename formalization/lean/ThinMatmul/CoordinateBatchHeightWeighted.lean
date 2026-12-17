import ThinMatmul.CoordinateBatchHeightMachine

/-! # Weighted coordinates of a transposed decoder
All integer terms of a projected wire read the same lifted algebra
wire. Each pair of basis indices changes only the last weighted row.
-/
namespace ThinMatmul.CoordinateBatchHeight
open CoordinateBatch (shift embed_basis)
open IntegerGates (Bounded)
open Lean.Grind Transpose ScanCircuit GroupedRect Copies
universe w
variable {A : Type w} [CommRing A] {I : Type} {a b r t : Nat}
  (D : Coordinates Int A a)

theorem weighted (B : Checked (b+a) I) (V : (I → Int) → Fin r → A)
    (port : ∀ w i, B.Has (fun z => D.coord i (V z w)))
    (p : Fin t → Fin r) (c : Fin t → A) (s : Fin t → Int)
    (constants : ∀ i j k, (D.coord i (D.base j * D.base k)).natAbs ≤ 1)
    (hc : ∀ j i, (D.coord i (c j)).natAbs ≤ 2^b)
    (hs : ∀ j, (s j).natAbs ≤ 1) :
    ∃ N : Network Int I (Fin t), N.outputs.entries = List.finRange t ∧
      Bounded N.gates (b+a) ∧
      N.cost ≤ B.N.cost + 2*(t*(2*a)) ∧
      ∀ z j, N.eval z j = D.coord D.index (c j*V z (p j))*s j := by
  let Y (z : I → Int) (j : Fin t) (_ : Unit) := D.coord D.index (c j*V z (p j))*s j
  have one : ∀ j ∈ List.finRange t, ∀ C : Checked (b+a) I, B.Keeps C.toBank → C.Builds (2*(2*a))
      (fun E => ∀ o, E.Has (fun z => Y z j o)) := by
    intro j _ C bc
    let W (_ : Unit) (i : Fin a) := D.coord D.index (c j*D.base i)*s j
    let P := Dense.network (Schedule.fin a) Dense.one (List.nodup_finRange _) (by decide) W
    let U (z : I → Int) (i : Fin a) := D.coord i (V z (p j))
    have height : ∀ o i, (W o i).natAbs ≤ 2^(b+a) := by
      intro o i
      unfold W
      rw [Int.natAbs_mul]
      exact Nat.le_trans (Nat.mul_le_mul (coefficient D constants _ (hc j) _ _) (hs j))
        (Nat.le_of_eq (Nat.mul_one _))
    obtain ⟨E,h,ce,out⟩ := C.call P U (fun i => bc _ (port (p j) i)) (dense _ _ _ _ _ height)
    have cost : P.cost = 2*(2*a) := by
      unfold P
      erw [Dense.cost,Schedule.size_fin,show Dense.one.size = 1 from rfl,Nat.mul_one]
      omega
    refine ⟨E,by rw [cost] at h; exact h,ce,?_⟩
    intro o
    have e : (fun z => P.eval (U z) o) = fun z => Y z j o := by
      funext z
      unfold P Y
      erw [Dense.correct,shift,MultiTensor.sum_mul]
      exact MultiTensor.congr_sum (List.finRange a) (fun i _ =>
        Int.mul_right_comm (D.coord D.index (c j * D.base i)) (s j) (U z i))
    exact e ▸ out o
  obtain ⟨C,h,bc,rows⟩ := B.repeatCalls (List.finRange t) (2*a) Y one
  rw [List.length_finRange] at h
  obtain ⟨N,cost,eval,safe⟩ := MergeBatchHeight.finish (Schedule.fin t) (List.nodup_finRange _)
    (fun z j => Y z j ()) (fun j => rows j (List.mem_finRange _) ()) (b+a) C.clean
  exact ⟨Bank.ports N (Schedule.fin t) (List.nodup_finRange _) id,rfl,safe,cost ▸ h,
    fun z j => congrFun (congrFun eval z) j⟩

/-- Lift the transpose and evaluate each weighted coefficient.
The final transpose pays for exactly the t integer inputs. -/
theorem decode [DecidableEq I] (P : Network A (Fin r) I)
    (p : Fin t → Fin r) (c : Fin t → A) (s : Fin t → Int)
    (constants : ∀ i j k, (D.coord i (D.base j * D.base k)).natAbs ≤ 1)
    (one : ∀ i, (D.coord i 1).natAbs ≤ 1) (okP : Small D P.gates b)
    (hc : ∀ j i, (D.coord i (c j)).natAbs ≤ 2^b)
    (hs : ∀ j, (s j).natAbs ≤ 1) :
    ∃ N : Network Int (Fin t) I, Bounded N.gates (b+a) ∧
      N.cost ≤ (P.cost+P.outputs.size)*(10*a^2)+2*(t*(2*a))+t ∧
      ∀ X i, N.eval X i = sumOn (List.finRange t) (fun j =>
        D.coord D.index (c j*P.eval (basis (p j)) i)*s j * X j) := by
  obtain ⟨B,cost,port⟩ := lift D P.transpose constants one (transpose D _ okP)
  obtain ⟨N,order,safe,price,ok⟩ := weighted D B
    (fun z => P.transpose.eval (D.embed ∘ z)) port p c s constants hc hs
  refine ⟨N.transpose,MergeBatchHeight.trans N safe,?_,?_⟩
  · have e := P.cost_transpose
    have le := Nat.mul_le_mul_right (10*a^2)
      (show P.transpose.cost ≤ P.cost + P.outputs.size by omega)
    have out : N.outputs.size = t := by rw [Schedule.size,order,List.length_finRange]
    have := N.cost_transpose
    omega
  · intro X i
    rw [Network.transpose_apply,order]
    apply MultiTensor.congr_sum
    intro j _
    rw [ok,embed_basis,Network.transpose_entry]

end ThinMatmul.CoordinateBatchHeight
