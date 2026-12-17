import ThinMatmul.ReaderResidueSample

/-!
# Residue labels across a window

A shift at any scale permutes the labels of the smallest stride d.
A shift divisible by d fixes every label. Reversing a block whose
length is a multiple of d reverses the d labels. Composing the
permutations gives an invertible labelling at every window prefix.
-/

namespace ThinMatmul.ReaderResidue
open Lean.Grind ThinMatmul.PolynomialSplit
variable {d h : Nat}

def label (hd : 0 < d) (i : Nat) : Fin d := ⟨i%d,Nat.mod_lt _ hd⟩

theorem pos_label (hd : 0 < d) (div : d ∣ h) (r : Fin h) (k : Nat) :
    label hd (pos r k) = label hd r.val := by
  apply Fin.ext
  change (r.val+h*k)%d = r.val%d
  obtain ⟨t,rfl⟩ := div
  rw [Nat.mul_assoc,Nat.add_mul_mod_self_left]

theorem label_pos (hd : 0 < d) (i : Nat) :
    pos (label hd i) (i/d) = i := Nat.mod_add_div i d

theorem label_reduce (hd : 0 < d) (hh : 0 < h) (div : d ∣ h) (i : Nat) :
    label hd (label hh i).val = label hd i :=
  Fin.ext (Nat.mod_mod_of_dvd i div)

theorem label_reverse (hd : 0 < d) (div : d ∣ h) (i : Fin h) :
    label hd i.rev.val = (label hd i.val).rev := by
  obtain ⟨m,e⟩ := div
  have size : m*d = h := (Nat.mul_comm _ _).trans e.symm
  have fit : i.val / d < m := (Nat.div_lt_iff_lt_mul hd).mpr (by rw [size]; exact i.isLt)
  have rev := pos_reverse (label hd i.val) fit
  rw [label_pos,size] at rev
  rw [Fin.val_rev,show h-(i.val+1)=h-1-i.val by omega,rev,pos_label hd (Nat.dvd_refl d)]
  exact Fin.ext (Nat.mod_eq_of_lt (label hd i.val).rev.isLt)

structure Relabel (d : Nat) where
  run : Fin d → Fin d
  undo : Fin d → Fin d
  left : ∀ i, undo (run i) = i
  right : ∀ i, run (undo i) = i

namespace Relabel
def same (d : Nat) : Relabel d := ⟨id,id,fun _ => rfl,fun _ => rfl⟩
def reverse (d : Nat) : Relabel d := ⟨Fin.rev,Fin.rev,Fin.rev_rev,Fin.rev_rev⟩
def inverse (f : Relabel d) : Relabel d := ⟨f.undo,f.run,f.right,f.left⟩

def thenDo (f g : Relabel d) : Relabel d where
  run i := g.run (f.run i)
  undo i := f.undo (g.undo i)
  left i := by rw [g.left,f.left]
  right i := by rw [f.right,g.right]

def translate (hd : 0 < d) (t : Nat) : Relabel d where
  run i := label hd (i.val+t)
  undo i := label hd (i.val+(d-t%d))
  left i := by
    apply Fin.ext
    change ((i.val+t)%d + (d-t%d))%d = i.val
    rw [Nat.add_mod i.val t d,Nat.mod_eq_of_lt i.isLt,Nat.mod_add_mod,Nat.add_assoc,
      Nat.add_sub_of_le (Nat.le_of_lt (Nat.mod_lt t hd)),Nat.add_mod_right,
      Nat.mod_eq_of_lt i.isLt]
  right i := by
    apply Fin.ext
    change ((i.val+(d-t%d))%d + t)%d = i.val
    rw [Nat.add_mod _ t d,Nat.mod_mod,Nat.mod_add_mod,Nat.add_assoc,
      Nat.sub_add_cancel (Nat.le_of_lt (Nat.mod_lt t hd)),Nat.add_mod_right,
      Nat.mod_eq_of_lt i.isLt]

theorem translate_label (hd : 0 < d) (t i : Nat) :
    (translate hd t).run (label hd i) = label hd (i+t) :=
  Fin.ext (Nat.mod_add_mod i d t)

theorem translate_fixed (hd : 0 < d) (div : d ∣ h) (i : Fin d) :
    (translate hd h).run i = i := by
  apply Fin.ext
  change (i.val+h)%d = i.val
  rw [Nat.add_mod,Nat.mod_eq_zero_of_dvd div,Nat.add_zero,Nat.mod_mod,Nat.mod_eq_of_lt i.isLt]

theorem injective (f : Relabel d) {i j : Fin d} (e : f.run i = f.run j) : i = j := by
  simpa only [f.left] using congrArg f.undo e

def chain : List (Relabel d) → Relabel d
  | [] => same d
  | f::l => f.thenDo (chain l)

theorem chain_append (l r : List (Relabel d)) (i : Fin d) :
    (chain (l++r)).run i = (chain r).run ((chain l).run i) := by
  induction l generalizing i with
  | nil => rfl
  | cons f l ih => exact ih (f.run i)

theorem chain_inverse (l : List (Relabel d)) (i : Fin d) :
    (chain (l.reverse.map inverse)).run i = (chain l).undo i := by
  induction l with
  | nil => rfl
  | cons f l ih =>
    rw [List.reverse_cons,List.map_append,chain_append,ih]
    rfl

end Relabel

theorem shift_label {K : Type _} [AddCommGroup K] (hd : 0 < d)
    (t : Nat) (x : Poly K) (i : Nat) (nz : shift t x i ≠ 0) :
    (Relabel.translate hd t).run (label hd (i-t)) = label hd i := by
  have le : t ≤ i := by
    by_cases h : t ≤ i
    · exact h
    · simp [shift,h] at nz
  rw [Relabel.translate_label,Nat.sub_add_cancel le]

theorem multiple_shift {K : Type _} [AddCommGroup K] (hd : 0 < d) (div : d ∣ h)
    (x : Poly K) (i : Nat) (nz : shift h x i ≠ 0) :
    label hd (i-h) = label hd i :=
  (Relabel.translate_fixed hd div _).symm.trans (shift_label hd h x i nz)

end ThinMatmul.ReaderResidue
