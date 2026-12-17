import ThinMatmul.ReaderResidueLabels
import ThinMatmul.BinarySlice

/-!
# Nonzero entries of the two split maps

The entry lemmas use the same input and output matrices as the
two-label batch restriction. They only require alignment of the two
lengths on the reader in question. The ordinary block fixes a residue
and the exchanged block reverses it on both readers.
-/

namespace ThinMatmul.ReaderResidue
open Lean.Grind ThinMatmul.PolynomialSplit ThinMatmul.BinarySplit
open ThinMatmul.BatchRestriction (Cell impulse coefficient shifted)
open ThinMatmul.Interpolate (Local unitPoly)
universe u
variable {K : Type u} [Field K] {h d a b c m n p : Nat}

def childLabel (d : Nat) (l : Fin 4) : Relabel d :=
  if l = 0 then .same d else .reverse d

theorem fixed (hd : 0 < d) (hh : 0 < h) (div : d ∣ h) (j k : Nat)
    (e : label hh j = label hh k) : label hd j = label hd k := by
  rw [← label_reduce hd hh div j,← label_reduce hd hh div k,e]

theorem reversed (hd : 0 < d) (hh : 0 < h) (div : d ∣ h) (j k : Nat)
    (e : (label hh j).rev = label hh k) : (label hd j).rev = label hd k := by
  rw [← label_reduce hd hh div j,← label_reduce hd hh div k,← label_reverse hd div,e]

theorem zero_unit (hh : 0 < h) (r : Fin h) (i : Nat)
    (ne : r ≠ label hh i) : sample r (unitPoly (K := K) i) = 0 := by
  funext k
  have h : pos r k ≠ i := by
    intro e
    apply ne
    rw [← e,pos_label hh (Nat.dvd_refl h)]
    exact Fin.ext (Nat.mod_eq_of_lt r.isLt).symm
  simp [sample,unitPoly,h]

theorem zero_single (hh : 0 < h) (r : Fin h) (x : Local (p+2))
    (ne : r ≠ label hh x.2) : samples r (single (K := K) x) = 0 := by
  funext j
  simp only [samples,single]
  split
  · exact zero_unit hh r x.2 ne
  · rfl

theorem zero_impulse (hh : 0 < h) (r : Fin h) (i : Cell p n)
    (ne : r ≠ label hh i.2.val) : samples r (impulse (K := K) i) = 0 := by
  funext j k
  have h : i.2.val ≠ pos r k := by
    intro e
    apply ne
    rw [e,pos_label hh (Nat.dvd_refl h)]
    exact Fin.ext (Nat.mod_eq_of_lt r.isLt).symm
  simp [samples,sample,impulse,h]

theorem zero_U : U h (0 : Rows K (m+1)) = 0 := by
  have e := U_add h (0 : Rows K (m+1)) 0
  rw [AddCommMonoid.add_zero] at e
  exact (AddCommGroup.add_left_inj _).mp (e.symm.trans (AddCommMonoid.zero_add _).symm)

theorem zero_lift : lift h m b c (0 : Poly K) = 0 := by
  have e := lift_add h m b c (0 : Poly K) 0
  rw [AddCommMonoid.add_zero] at e
  exact (AddCommGroup.add_left_inj _).mp (e.symm.trans (AddCommMonoid.zero_add _).symm)

theorem zero_pull : pull h (0 : Rows K (m+1)) = 0 := by
  have e := pull_add h (0 : Rows K (m+1)) 0
  rw [AddCommMonoid.add_zero] at e
  exact (AddCommGroup.add_left_inj _).mp (e.symm.trans (AddCommMonoid.zero_add _).symm)

theorem zero_Q : Q h b c (0 : Rows K (m+1)) = 0 := by
  have e := Q_add h b c (0 : Rows K (m+1)) 0
  rw [AddCommMonoid.add_zero] at e
  exact (AddCommGroup.add_left_inj _).mp (e.symm.trans (AddCommMonoid.zero_add _).symm)

theorem input_entry (hd : 0 < d) (hh : 0 < h) (div : d ∣ h)
    (hb : h ∣ b) (hc : h ∣ c+a) (l : Fin 4) (x : Local (p+2)) (i : Cell p (b+h))
    (nz : inputMap (K := K) a b c h l x i ≠ 0) :
    (childLabel d l).run (label hd i.2.val) = label hd x.2 := by
  have hit : samples (label hh i.2.val) (source (K := K) a b c h l x) ≠ 0 := by
    intro e
    have v := congrFun (congrFun e i.1) (i.2.val/h)
    simp only [samples,sample,label_pos,zero_at] at v
    exact nz v
  unfold source at hit
  unfold childLabel
  split
  · rename_i hl
    apply fixed hd hh div
    by_cases e : label hh i.2.val = label hh x.2
    · exact e
    · rw [ite_eq_left hl,samples_U,zero_single hh _ _ e,zero_U] at hit
      contradiction
  · rename_i hl
    apply reversed hd hh div
    by_cases e : (label hh i.2.val).rev = label hh x.2
    · exact e
    · have rb := Nat.div_mul_cancel hb
      have rc := Nat.div_mul_cancel hc
      have eq := samples_lift (label hh i.2.val) p (b/h) ((c+a)/h) (unitPoly (K := K) x.2)
      rw [rb,rc,zero_unit hh _ _ e,zero_lift] at eq
      rw [ite_eq_right hl] at hit
      exact False.elim (hit eq)

theorem output_entry (hd : 0 < d) (hh : 0 < h) (div : d ∣ h)
    (hb : h ∣ b+a) (hc : h ∣ c) (l : Fin 4) (x : Local (p+2)) (i : Cell p (b+h+a))
    (nz : outputMap (K := K) a b c h l x i ≠ 0) :
    (childLabel d l).run (label hd i.2.val) = label hd x.2 := by
  unfold outputMap readout at nz
  unfold childLabel
  split
  · rename_i hl
    apply fixed hd hh div
    rw [ite_eq_left hl] at nz
    by_cases e : label hh x.2 = label hh i.2.val
    · exact e.symm
    · have eq := samples_pull (label hh x.2) (impulse (K := K) i)
      rw [zero_impulse hh _ _ e,zero_pull] at eq
      have v := congrFun (congrFun eq x.1) (x.2/h)
      simp only [samples,sample,label_pos,zero_at] at v
      exact False.elim (nz v)
  · rename_i hl
    apply reversed hd hh div
    rw [ite_eq_right hl] at nz
    by_cases e : (label hh x.2).rev = label hh i.2.val
    · rw [← e,Fin.rev_rev]
    · have eq := sample_Q (label hh x.2) ((b+a)/h) (c/h) (impulse (K := K) i)
      rw [Nat.div_mul_cancel hb,Nat.div_mul_cancel hc,zero_impulse hh _ _ e,zero_Q] at eq
      have v := congrFun eq (x.2/h)
      simp only [sample,label_pos,zero_at] at v
      exact False.elim (nz v)

theorem held_entry (hd : 0 < d) (t : Fin (a+1)) (x : Cell p n) (y : Cell p (n+a))
    (nz : coefficient (K := K) t x y ≠ 0) :
    (Relabel.translate hd t.val).run (label hd x.2.val) = label hd y.2.val := by
  have eq : shifted t x = y := by
    by_cases e : shifted t x = y
    · exact e
    · simp [coefficient,e] at nz
  rw [← eq,Relabel.translate_label]
  rfl

end ThinMatmul.ReaderResidue
