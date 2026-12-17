import ResidueFinishXChildren

/-! Compute the ordinary ordinal of a block from its prime powers.
Only forward Chinese-remainder encoding is needed, even for the
inverse transform. It reverses the input before residue extraction. -/
set_option autoImplicit false
set_option maxHeartbeats 1700000
set_option maxRecDepth 7800
namespace ThinMatmul.IntegralAlgebra.Modular.Expr.Select.Numeric
open Initial.Replay (Decisions)
open Initial.Replay.GradeMeter (dims formIssue)
open Population (ell)
open ColumnX (Good volume Address port layoutOf ordered padded sendLeft sendRight rows)
open SingleRun.Spare (reserved)
open SpareCopies (coords)
variable {M n d b v N : ℕ} {hm : 0 < M} {B U : Type}

open ColumnX (Code)
open Fourier (Digit factors encode)
variable {S T : Type} {k k' f f' : ℕ} {ok : U → Prop} {a : U → S} {c : U → T}
    {F : U → S → K hm} {G : U → T → K hm}

abbrev Key := ℕ × ℕ

def combineKeys (x y : Key) : Key := (x.1*y.1,x.2*y.1+y.2)
def emptyKey : Key := (1,0)
def chinese : List ℕ → ℕ → Key
  | [],_ => emptyKey
  | p::ps,i => combineKeys (p,i%p) (chinese ps (i%ps.prod))

def codeKey (x : Code hm n k f ok a F) (pre : Bool) (t : S) : Key :=
  (volume x.fs,(ordered x.fs x.tests x.good ((if pre then x.source else x.target) t)).val)

theorem order_ix (s : Axes hm) (t : Decisions s) (h : Good n s) (x : coords s) :
    (ordered s t h x).val = ix (rows s) x := by
  let _ := t.coordEq
  exact rank_eq _ _

theorem combine_keys (x : Code hm n k f ok a F) (y : Code hm n k' f' ok c G) (pre : Bool)
    (t : S × T) :
    codeKey (x.times y) pre t = combineKeys (codeKey x pre t.1) (codeKey y pre t.2) := by
  apply Prod.ext
  · change volume (x.fs++y.fs) = volume x.fs * volume y.fs
    simp only [volume,List.map_append,List.prod_append]
  · simp only [codeKey,combineKeys,order_ix]
    let u := if pre then x.source t.1 else x.target t.1
    let v := if pre then y.source t.2 else y.target t.2
    have e := join_ix x.fs y.fs (x.times y).good u v
    rw [← Initial.Replay.merge_eq] at e
    cases pre <;> exact e

theorem unit_key (hm : 0 < M) (n : ℕ) (ok : U → Prop) (pre : Bool) (i : Unit) :
    codeKey (Code.unit hm n ok) pre i = emptyKey := by
  cases i;cases pre <;> rfl

theorem radix_prod (z : List (Digit (K hm))) : (z.map Digit.n).prod = Fourier.modulus z := by
  induction z with
  | nil => rfl
  | cons a z ih => rw [List.map_cons,List.prod_cons,ih,Fourier.modulus]

theorem chinese_ix (z : List (Digit (K hm))) (q : Good n (factors z))
    (i : Fin (Fourier.modulus z)) :
    (volume (factors z),ix (rows (factors z)) (Fourier.encode z i)) = chinese (z.map Digit.n) i.val := by
  induction z with
  | nil =>
    exact Prod.ext rfl (ix_eq _ (List.nodup_singleton _) _ 0 rfl)
  | cons a z ih =>
    have g : Good n (factors z) := fun u h => q _ (List.mem_cons_of_mem _ h)
    let r := Fourier.residues a.pos (Fourier.modulus_pos z) i
    rw [List.map_cons,chinese,radix_prod]
    change (a.factor.rows.size*volume (factors z),
      ix (a.factor.rows.pair (rows (factors z))) (r.1,Fourier.encode z r.2)) =
      combineKeys (a.n,i.val%a.n) (chinese (z.map Digit.n) r.2.val)
    rw [← ih g,ix_pair _ _ (List.nodup_finRange _) (ColumnX.row_nd _ g),ColumnX.row_count]
    change ((Schedule.fin a.n).size*_,ix (Schedule.fin a.n) r.1 * _ + _) = _
    rw [ix_finite,Schedule.size_fin]
    rfl

def ordersOf {w : ℕ} (hm : 0 < M) (hw : 0 < w) (dv : w ∣ M) :=
  (parts hm hw dv).out.1.map Fourier.Part.size

theorem ordersOf_eq {w : ℕ} (hm : 0 < M) (hw : 0 < w) (dv : w ∣ M) :
    ordersOf hm hw dv = (digits hm hw dv).map Digit.n := by
  rw [ordersOf,(parts hm hw dv).ok,digits,List.map_map]
  rfl

end ThinMatmul.IntegralAlgebra.Modular.Expr.Select.Numeric
