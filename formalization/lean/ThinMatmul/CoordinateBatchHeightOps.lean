import ThinMatmul.CoordinateBatchHeightBank

/-! Integer entries of the multiplication table introduce at most a
factor a in the absolute value of a scalar coefficient. -/

namespace ThinMatmul.CoordinateBatchHeight
open Lean.Grind Transpose ScanCircuit GroupedRect Copies
open CoordinateBatch (shift)
universe w
variable {A : Type w} [CommRing A] {I : Type} {a b : Nat}
  (D : Coordinates Int A a)

theorem coefficient (constants : ∀ i j k, (D.coord i (D.base j * D.base k)).natAbs ≤ 1)
    (c : A) (h : ∀ i, (D.coord i c).natAbs ≤ 2^b) (i j : Fin a) :
    (D.coord i (c * D.base j)).natAbs ≤ 2^(b+a) := by
  rw [CommSemiring.mul_comm,shift]
  have aux (l : List (Fin a)) :
      (sumOn l (fun k => D.coord i (D.base j * D.base k) * D.coord k c)).natAbs ≤
        l.length * 2^b := by
    induction l with
    | nil => simp
    | cons k l ih =>
      rw [sumOn_cons,List.length_cons,Nat.succ_mul,Nat.add_comm _ (2^b)]
      apply Nat.le_trans (Int.natAbs_add_le ..)
      apply Nat.add_le_add _ ih
      rw [Int.natAbs_mul]
      exact Nat.le_trans (Nat.mul_le_mul (constants i j k) (h k)) (Nat.le_of_eq (Nat.one_mul _))
  apply Nat.le_trans (aux _)
  rw [List.length_finRange,Nat.pow_add,Nat.mul_comm a]
  exact Nat.mul_le_mul_left _ (Nat.le_of_lt Nat.lt_two_pow_self)

theorem mix (B : Checked b I) (X Y : (I → Int) → Fin a → Int) (c : Fin a → Int)
    (hx : ∀ i, B.Has (fun z => X z i)) (hy : ∀ i, B.Has (fun z => Y z i))
    (small : ∀ i, (c i).natAbs ≤ 2^b) :
    B.Builds (8*a) (fun C => ∀ i, C.Has (fun z => X z i + c i * Y z i)) := by
  let V (z : I → Int) (i : Fin a) (_ : Unit) := X z i + c i * Y z i
  have one : ∀ i ∈ List.finRange a, ∀ C : Checked b I, B.Keeps C.toBank → C.Builds (2*4)
      (fun E => ∀ o, E.Has (fun z => V z i o)) := by
    intro i _ C bc
    let W (_ : Unit) (b : Bool) : Int := if b then c i else 1
    let P := Dense.network Schedule.bits Dense.one (by decide) (by decide) W
    let U (z : I → Int) (b : Bool) := if b then Y z i else X z i
    have ports : ∀ b, C.Has (fun z => U z b) := by
      intro b
      cases b
      · exact bc _ (hx i)
      · exact bc _ (hy i)
    have height : ∀ o k, (W o k).natAbs ≤ 2^b := by
      intro o k
      cases k
      · exact Nat.two_pow_pos _
      · exact small i
    obtain ⟨E,h,ce,out⟩ := C.call P U ports (dense _ _ _ _ _ height)
    have price : P.cost = 8 := by rw [show P = _ from rfl,Dense.cost]; rfl
    refine ⟨E,by rw [price] at h; exact h,ce,?_⟩
    intro o
    have e : (fun z => P.eval (U z) o) = fun z => V z i o := by
      funext z
      unfold P
      rw (config := {transparency := .default}) [Dense.correct]
      simp [ScanCircuit.dot,Schedule.bits,W,U,V]
    exact e ▸ out o
  obtain ⟨C,h,bc,values⟩ := B.repeatCalls (List.finRange a) 4 V one
  rw [List.length_finRange,Nat.mul_comm a,← Nat.mul_assoc] at h
  exact ⟨C,h,bc,fun i => values i (List.mem_finRange _) ()⟩

theorem scale (constants : ∀ i j k, (D.coord i (D.base j * D.base k)).natAbs ≤ 1)
    (B : Checked (b+a) I) (x : (I → Int) → A) (c : A)
    (h : ∀ i, (D.coord i c).natAbs ≤ 2^b)
    (port : ∀ i, B.Has (fun z => D.coord i (x z))) :
    B.Builds (8*a^2) (fun C => ∀ i, C.Has (fun z => D.coord i (c*x z))) := by
  let P := Dense.network (Schedule.fin a) (Schedule.fin a)
    (List.nodup_finRange _) (List.nodup_finRange _) (fun i j => D.coord i (c*D.base j))
  let U := fun z i => D.coord i (x z)
  obtain ⟨C,h,bc,out⟩ := B.call P U port (dense _ _ _ _ _ (coefficient D constants c h))
  have size : P.cost ≤ 8*a^2 := by
    unfold P
    rw (config := {transparency := .default}) [Dense.cost,Schedule.size_fin,Nat.mul_assoc]
    have p := Nat.le_self_pow (by decide : 2 ≠ 0) a
    rw [← Nat.pow_two]
    omega
  refine ⟨C,Nat.le_trans h (Nat.add_le_add_left size _),bc,?_⟩
  intro i
  have e : (fun z => P.eval (U z) i) = fun z => D.coord i (c*x z) := by
    funext z
    unfold P
    rw (config := {transparency := .default}) [Dense.correct,shift]
    rfl
  exact e ▸ out i

end ThinMatmul.CoordinateBatchHeight
