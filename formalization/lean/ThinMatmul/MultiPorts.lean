import ThinMatmul.MultiTerminal
import ThinMatmul.LayerStages

/-!
# Exposing a terminal rank formula as layer ports

The reader and output coefficients come directly from the restricted
rank formula. Only the first pairing has to be implemented by the
layer sequence. Multiple products may share the same output slot
of this first map.
-/

namespace ThinMatmul.MultiTerminal
open Lean.Grind ThinMatmul.MultiTensor ThinMatmul.ScanCircuit
open ThinMatmul.Copies (XIndex YIndex)
open ThinMatmul.Transpose (pairing pairing_swap)
universe u
variable {K : Type u} [CommRing K] {d b k : Nat} {J : Type}

theorem schedule_sum (f : YIndex d b k → K) :
    sumOn (Copies.schedule d b k).entries f =
    sumOn (List.finRange d) (fun g => sumOn (List.finRange b)
      (fun i => sumOn (List.finRange k) (fun j => f (g,i,j)))) := by
  change sumOn (PackedDigit.cross (List.finRange d)
    (PackedDigit.cross (List.finRange b) (List.finRange k))) f = _
  simp only [pair_sum]

theorem output_sum (x : XIndex d b → K) (y : YIndex d b k → K) (o : YIndex d b k) :
    (copies K d b k).form x y (delta (I := YIndex d b k) o) =
    sumOn (Copies.schedule d b b).entries (fun i =>
      delta o.1 i.1 * (delta o.2.1 i.2.1 * (x i * y (o.1,i.2.2,o.2.2)))) := by
  unfold Tensor.form
  apply congr_sum
  intro i _
  refine Eq.trans ?_ (pick _ (schedule_nd d b k) (o.1,i.2.2,o.2.2) (Schedule.covers _ _)
    (fun j => delta o.1 i.1 * (delta o.2.1 i.2.1 * (x i * y j))))
  apply congr_sum
  intro j _
  refine Eq.trans ?_ (pick _ (schedule_nd d b k) o (Schedule.covers _ _)
    (fun z => delta (z.1,i.2.2,z.2.2) j *
      (delta z.1 i.1 * (delta z.2.1 i.2.1 * (x i * y j)))))
  apply congr_sum
  intro z _
  change entry i j z * (x i * y j * delta o z) = _
  unfold entry
  grind

theorem copies_form (x : XIndex d b → K) (y : YIndex d b k → K) (o : YIndex d b k) :
    (copies K d b k).form x y (delta (I := YIndex d b k) o) = Copies.Formula.target o x y := by
  rw [output_sum,schedule_sum]
  simp only [sumOn_mul]
  rw [pick _ (List.nodup_finRange _) _ (List.mem_finRange _),
    pick _ (List.nodup_finRange _) _ (List.mem_finRange _)]
  rfl

theorem get_sum (l : List J) (f : J → K) :
    sumOn (List.finRange l.length) (fun i => f (l.get i)) = sumOn l f := by
  have h : (List.finRange l.length).map l.get = l := by
    apply List.ext_getElem <;> simp
  rw [← PowerFormula.sum_map _ l.get f,h]

theorem convert (l : List J) (x a : J → K) :
    sumOn l (fun i => x i * a i) = pairing l a x := pairing_swap l x a

variable (R : Rank (copies K d b k))

def first (x : XIndex d b → K) (w : Fin R.terms) :=
  pairing (Copies.schedule d b b).entries (fun i => R.formula.maps.left i (R.wires.get w)) x

def right (w : Fin R.terms) (j : YIndex d b k) :=
  R.formula.maps.right j (R.wires.get w)

def output (o : YIndex d b k) (w : Fin R.terms) :=
  R.formula.maps.out o (R.wires.get w)

theorem evaluate (x : XIndex d b → K) (y : YIndex d b k → K) (o : YIndex d b k) :
    sumOn (List.finRange R.terms) (fun w => output R o w *
      (first R x w * pairing (Copies.schedule d b k).entries (right R w) y)) =
    Copies.Formula.target o x y := by
  letI := R.eq
  let L := fun w => pairing (Copies.schedule d b b).entries
    (fun i => R.formula.maps.left i w) x
  let B := fun w => pairing (Copies.schedule d b k).entries
    (fun i => R.formula.maps.right i w) y
  let H := fun w => R.formula.maps.out o w * (L w * B w)
  refine Eq.trans (get_sum R.wires H) ?_
  refine Eq.trans ?_ ((Maps.apply R.formula.valid x y (delta (I := YIndex d b k) o)).trans (copies_form x y o))
  rw [diag_form _ R.distinct]
  apply congr_sum
  intro w _
  have t := pick _ (schedule_nd d b k) o (Schedule.covers _ _) (fun z => R.formula.maps.out z w)
  have l := convert (Copies.schedule d b b).entries x (fun i => R.formula.maps.left i w)
  have r := convert (Copies.schedule d b k).entries y (fun i => R.formula.maps.right i w)
  have mul_congr : ∀ {a b c d : K}, a = b → c = d → a * c = b * d := by
    intro a b c d e h
    rw [e,h]
  exact (CommSemiring.mul_comm (R.formula.maps.out o w) (L w * B w)).trans
    (mul_congr (mul_congr l.symm r.symm) t.symm)

variable {E S : Type} [CommRing E] (P : Rank (copies E d b k))
  (entry : S → XIndex d b) (slot : Fin P.terms → S)

def ports : Layer.Ports E S d b k P.terms :=
  ⟨entry,slot,right P,output P⟩

theorem ports_correct (f : (S → E) → S → E)
    (eq : ∀ X w, f (X ∘ entry) (slot w) = first P X w) :
    (ports P entry slot).Correct f := by
  intro X Y o
  simp only [ports,eq]
  exact evaluate P X Y o

end ThinMatmul.MultiTerminal
