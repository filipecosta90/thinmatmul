import OneGridFinal
import ThinMatmul.GroupedRectBank

/-! When the tile runs beyond the square, its padded ordinary entries
give the same zero first form. They need only one panel key. -/
set_option autoImplicit false
set_option maxHeartbeats 800000
set_option maxRecDepth 5500
namespace ThinMatmul.SectionThree
open GroupedRect OneGrid FiniteFormula
noncomputable section
universe u
variable {K : Type u} [Field K] {N a b k u v e p q : ℕ} {Q : Type}
  {G : Plan K a b k e Q}

abbrev BlockKey (p q e : ℕ) := Option (Grid p q) ⊕ Fin e

def reading (p q : ℕ) : Grid a b ⊕ Fin e → BlockKey p q e
  | .inl j => .inl (if h : j.1.val < p ∧ j.2.val < q then
      some (⟨j.1.val,h.1⟩,⟨j.2.val,h.2⟩) else none)
  | .inr z => .inr z

theorem padded (X : Grid N N → K) (rows : N ≤ p*u) (cols : N ≤ q*v)
    (i : Grid u v) (j : Grid a b) (miss : ¬(j.1.val < p ∧ j.2.val < q)) :
    Recipe.unpack (a:=a) (b:=b) (Recipe.extend X) (i,j) = 0 := by
  by_cases h : j.1.val < p
  · have le : N ≤ (Copies.combine j.2 i.2).val :=
      cols.trans ((Nat.mul_le_mul_right v (by omega : q ≤ j.2.val)).trans (Nat.le_add_right _ _))
    simp [Recipe.unpack,Recipe.extend,not_lt.mpr le]
  · have le : N ≤ (Copies.combine j.1 i.1).val :=
      rows.trans ((Nat.mul_le_mul_right u (by omega : p ≤ j.1.val)).trans (Nat.le_add_right _ _))
    simp [Recipe.unpack,Recipe.extend,not_lt.mpr le]

theorem same_reading (C : G.Networks u v) (ordinary : Ordinary G)
    (X : Grid N N → K) (rows : N ≤ p*u) (cols : N ≤ q*v) (i : Grid u v)
    {r t : Grid a b ⊕ Fin e} (eq : reading p q r = reading p q t) :
    C.first.eval (Recipe.unpack (Recipe.extend X)) (i,r) =
    C.first.eval (Recipe.unpack (Recipe.extend X)) (i,t) := by
  cases r with
  | inr z =>
    cases t with
    | inl j => simp [reading] at eq
    | inr y => simp only [reading,Sum.inr.injEq] at eq; rw [eq]
  | inl j =>
    cases t with
    | inr z => simp [reading] at eq
    | inl l =>
      rw [C.first_ok,C.first_ok,ordinary,ordinary]
      simp only [reading,Sum.inl.injEq] at eq
      split_ifs at eq with hj hl hl
      · have h : j = l := Prod.ext (Fin.ext (congrArg (fun x => x.1.val) (Option.some.inj eq)))
          (Fin.ext (congrArg (fun x => x.2.val) (Option.some.inj eq)))
        rw [h]
      · rw [padded X rows cols i j hj,padded X rows cols i l hl]

def allKeys (A : Type) [Fintype A] : Schedule A :=
  ⟨Finset.univ.toList,fun _ => by simp⟩

def regroup (G : Plan K a b k e Q) (back : BlockKey p q e → Grid a b ⊕ Fin e) :
    Recipe K a b k (BlockKey p q e) Q where
  pool := allKeys _
  distinct := Finset.nodup_toList _
  wires := G.wires
  key z := reading p q (G.key z)
  first z := G.first (back z)
  right := G.right
  decode := G.decode

def redirect (C : G.Networks u v) (back : BlockKey p q e → Grid a b ⊕ Fin e) :
    (regroup G back).Networks u v where
  first := Bank.ports C.first (allKeys _) (Finset.nodup_toList _)
    (fun t => (t.1,back t.2))
  right := C.right
  decode := C.decode
  first_ok x i z := C.first_ok x i (back z)
  right_ok := C.right_ok
  decode_ok := C.decode_ok

theorem regroup_size (G : Plan K a b k e Q) (back : BlockKey p q e → Grid a b ⊕ Fin e) :
    (regroup G back).pool.size ≤ p*q+(e+1) := by
  have h := (regroup G back).distinct.length_le_card
  simpa only [Schedule.size,BlockKey,Grid,Fintype.card_sum,Fintype.card_option,Fintype.card_prod,
    Fintype.card_fin,Nat.add_assoc,Nat.add_comm 1 e] using h

theorem redirected_products [DecidableEq Q] {l : ℕ} {P : Panel.Plan u v l}
    (C : G.Networks u v) (ordinary : Ordinary G) (D : Panel.Fast K P) (good : D.Valid)
    (hl : 0 < l) (X : Grid N N → K) (Y : Grid (b*v) k → K)
    (rows : N ≤ p*u) (cols : N ≤ q*v)
    (back : BlockKey p q e → Grid a b ⊕ Fin e)
    (same : ∀ z : Grid a b ⊕ Fin e, reading p q (back (reading p q z)) = reading p q z) :
    (regroup G back).productTable (redirect C back) D hl (Recipe.extend X) Y =
      G.productTable C D hl (Recipe.extend X) Y := by
  funext z i
  unfold Recipe.productTable
  rw [Recipe.dispatch_eq _ D hl good,Recipe.dispatch_eq _ D hl good]
  refine congrArg (ScanCircuit.sumOn _) ?_
  funext j
  exact congrArg (· * _) (same_reading C ordinary X rows cols (i,j) (same (G.key z)))

theorem redirected_crop [DecidableEq Q] {l m : ℕ} {P : Panel.Plan u v l}
    (C : G.Networks u v) (ordinary : Ordinary G) (D : Panel.Fast K P) (good : D.Valid)
    (hl : 0 < l) (hu : 0 < u) (left : N ≤ a*u) (width : m ≤ k)
    (X : Grid N N → K) (Y : Grid N m → K) (o : Grid N m)
    (rows : N ≤ p*u) (cols : N ≤ q*v)
    (back : BlockKey p q e → Grid a b ⊕ Fin e)
    (same : ∀ z : Grid a b ⊕ Fin e, reading p q (back (reading p q z)) = reading p q z) :
    (regroup G back).crop (redirect C back) D hl hu left width X Y o =
      G.crop C D hl hu left width X Y o := by
  unfold Recipe.crop Recipe.execute Recipe.blocks
  rw [redirected_products C ordinary D good hl X _ rows cols back same]
  rfl

end
end ThinMatmul.SectionThree
