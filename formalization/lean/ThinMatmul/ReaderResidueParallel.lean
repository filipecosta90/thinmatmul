import ThinMatmul.ReaderResidueLabels
import ThinMatmul.ReaderSwap

/-!
# Putting the copy basis back at stride h

The ordinary coordinates are sampled in increasing degree order.
The exchanged coordinate has its full order reversed, including
both the residue and the index within that residue. The formulas
below verify the actual stride-h U and Q identities for the chosen
copy directions, in addition to the two-sided inverse.
-/

namespace ThinMatmul.ReaderResidue
open Lean.Grind ThinMatmul.ReaderSwap
open ThinMatmul.PolynomialSplit (Rows Poly)
universe u
variable {K : Type u} [CommRing K] {h n m c : Nat} {s : Bool}

def weave (hh : 0 < h) (x : Fin h → Rows K m) : Rows K m :=
  fun i t => x (label hh t) i (t/h)

omit [CommRing K] in
theorem unweave (hh : 0 < h) (x : Fin h → Rows K m) (r : Fin h) :
    samples r (weave hh x) = x r := by
  have eq (t : Nat) : label hh (pos r t) = r :=
    (pos_label hh (Nat.dvd_refl h) r t).trans (Fin.ext (Nat.mod_eq_of_lt r.isLt))
  funext i t
  simp only [samples,sample,weave,eq]
  simp only [pos,Nat.add_mul_div_left _ _ hh,
    Nat.div_eq_of_lt r.isLt,Nat.zero_add]

omit [CommRing K] in
theorem reweave (hh : 0 < h) (x : Rows K m) :
    weave hh (fun r => samples r x) = x := by
  funext i t
  simp only [weave,samples,sample,label_pos]

/-- The empty row count is excluded by the split parameters. This
    wrapper accepts an arbitrary row count without a cast. -/
def readQ (h b c : Nat) : {m : Nat} → Rows K m → Poly K
  | 0, _ => fun _ => 0
  | _+1, x => BinarySplit.Q h b c x

theorem readQ_sample (hm : 0 < m) (x : Rows K m) (r : Fin h) (j : Fin c) (b : Nat) :
    readQ h (b*h) (c*h) x (pos r.rev j.rev.val) =
      segment b c (samples r x) j := by
  cases m with
  | zero => omega
  | succ m =>
    have e := congrFun (sample_Q r.rev b c x) j.rev.val
    rw [Fin.rev_rev] at e
    rw [segment_rev]
    rw [Fin.val_rev,show c-(j.val+1) = c-1-j.val by omega] at e
    rw [Fin.val_rev,show c-(j.val+1) = c-1-j.val by omega]
    exact e

abbrev Inputs (K : Type u) [CommRing K] (s : Bool) (n h : Nat) :=
  Fin h → Child K s n

abbrev Outputs (K : Type u) [CommRing K] (s : Bool) (hn : 0 < n) (h : Nat) :=
  Fin h → Parent K s hn

/-- Change from the polynomial order on the children to increasing
    order in each copy of the finite split. -/
def align (x : Inputs K s n h) : Inputs K s n h :=
  fun r => ((x r).1,fun z => (x r.rev).2 (z.1,z.2.rev))

theorem align_twice (x : Inputs K s n h) : align (align x) = x := by
  funext r
  refine Prod.ext rfl ?_
  funext z
  simp [align]

def assemble (hn : 0 < n) (x : Inputs K s n h) : Outputs K s hn h :=
  fun r => lower hn (align x r)

def disassemble (hn : 0 < n) (y : Outputs K s hn h) : Inputs K s n h :=
  align (fun r => lowerInv hn (y r))

theorem assemble_disassemble (hn : 0 < n) (y : Outputs K s hn h) :
    assemble hn (disassemble hn y) = y := by
  funext r
  simp only [assemble,disassemble,align_twice,invert_right]

theorem disassemble_assemble (hn : 0 < n) (x : Inputs K s n h) :
    disassemble hn (assemble hn x) = x := by
  simp only [disassemble,assemble,invert_left,align_twice]

def fullRows (hh : 0 < h) (hn : 0 < n) (y : Outputs K s hn h) (i : Fin (n+1)) :
    Rows K (p s n) := weave hh (fun r => row (pack (y r).1.val (y r).2) i)

def childRows (hh : 0 < h) (x : Inputs K s n h) (i : Fin (n+1)) :
    Rows K (p s n+1) := weave hh (fun r => (x r).1.val i)

theorem ordinary_at_stride (hh : 0 < h) (x : Inputs K s n h)
    (i : Fin (n+1)) (r : Fin h) :
    samples r (BinarySplit.U h (childRows hh x i)) =
      row (synthesis (x r).1.val) i := by
  rw [samples_U,childRows,unweave,row_synthesis _ (x r).1.property]

/-- U at stride h plus an exchanged lift gives the assembled reader.
    In particular, removing the lift leaves the unmodified U block. -/
theorem assembled_rows (hh : 0 < h) (hn : 0 < n) (x : Inputs K s n h)
    (i : Fin (n+1)) (r : Fin h) (j : Fin (p s n)) (k : Fin (n+1)) :
    fullRows hh hn (assemble hn x) i j (pos r k.val) =
      BinarySplit.U h (childRows hh x i) j (pos r k.val) +
      directions (coeff (align x r).2) (i,j) k := by
  have lhs := congrFun (congrFun (unweave hh
    (fun r => row (pack (assemble hn x r).1.val (assemble hn x r).2) i) r) j) k.val
  have rhs := congrFun (congrFun (ordinary_at_stride hh x i r) j) k.val
  change samples r (fullRows hh hn (assemble hn x) i) j k.val =
    samples r (BinarySplit.U h (childRows hh x i)) j k.val + _
  rw [fullRows,lhs,rhs]
  simp only [assemble,lower_realizes,row,k.isLt,↓reduceDIte]
  rfl

theorem quotient_at_stride (hh : 0 < h) (hn : 0 < n) (x : Inputs K s n h)
    (i : Fin (n+1)) (r : Fin h) (j : Fin (a1 s n)) :
    readQ h (n*h) (a1 s n*h) (fullRows hh hn (assemble hn x) i)
      (pos r j.val) = (x r).2 (i,j) := by
  have e := readQ_sample (Nat.lt_trans hn (apart hn))
    (fullRows hh hn (assemble hn x) i) r.rev j.rev n
  rw [Fin.rev_rev,Fin.rev_rev] at e
  rw [e,fullRows,unweave,← quotient_row]
  simp only [assemble,lower_realizes,quotient_pack,quotient_lift hn]
  rw [synthesis_kernel hn _ (align x r.rev).1.property]
  simp [align,AddCommMonoid.zero_add]

end ThinMatmul.ReaderResidue
