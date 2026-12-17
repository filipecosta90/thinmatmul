import TiltFactoryRun
import TiltPlain

/-! A retained seed already contains vector steps on each side. Thus the
compact reader never needs to scan for a new register name. The table
it would rebuild pointwise can be used unchanged. -/
set_option autoImplicit false
set_option maxHeartbeats 900000
set_option maxRecDepth 5600
set_option cleanup.letToHave false
namespace ThinMatmul.BudgetTransfer.Flat
open ShortListScale SmoothOrders SingleRun
open private viewOf value nonempty from WindowReceipt
variable {I x y k m n d L t N : ℕ} {hn : 513 ≤ n} {j : Fin (n+1)}

theorem View.compact_extract (w : View I x y k m)
    (py : 0 < w.Y.length) (pz : 0 < w.Z.length) :
    w.extract.compact = w.extract := by
  have a : w.extract.rhs.code.isEmpty = false := by
    simp [Data.rhs,View.extract,store,IntegralLayers.cleared,List.length_pos_iff.mp py]
  have b : w.extract.out.code.isEmpty = false := by
    simp [Data.out,View.extract,store,IntegralLayers.cleared,List.length_pos_iff.mp pz]
  have l : w.extract.rhs.trim = w.extract.rhs := by
    unfold Bank.trim
    rw [a]
    rfl
  have r : w.extract.out.trim = w.extract.out := by
    unfold Bank.trim
    rw [b]
    rfl
  have target : w.extract.ports = fun i =>
      (w.f (w.ports i).1,w.g (w.ports i).2.1,w.h (w.ports i).2.2) :=
    read_tab _
  unfold Data.compact
  rw [l,r]
  dsimp only [Data.rhs,Data.out]
  rw [target]
  rfl

private theorem compact_cast {I' x' y' k' m' C : ℕ}
    (eq : {w : Data I x y k m // w.Valid n d C} =
      {w : Data I' x' y' k' m' // w.Valid n d C})
    (a : {w : Data I' x' y' k' m' // w.Valid n d C})
    (ei : I = I') (ex : x = x') (ey : y = y') (ek : k = k') (em : m = m')
    (h : a.val.compact = a.val) :
    (eq.mpr a).val.compact = (eq.mpr a).val := by
  subst I' x' y' k' m'
  exact h

theorem compact_emit (hl : 184921 ≤ L) (hd : Φ n ≤ d) (hu : d ≤ n^5)
    (g : Marks hn d L j) (i : choices n) (u : Kits hl hd hu g i) :
    (emit hl hd hu g i u).val.compact = (emit hl hd hu g i u).val := by
  let a := script hn d j
  unfold emit
  dsimp only [id]
  refine compact_cast _ _ rfl (side_eq L a 1) (side_eq L a 2) (side_eq L a 0) rfl ?_
  refine compact_cast _ _ rfl rfl rfl rfl (congrFun (get_record (primes n)
    (IntegralPlain.chosen (script hn d j))) i) ?_
  dsimp only
  rw [← value hl hd hu g i u]
  obtain ⟨py,pz⟩ := nonempty hl hd hu g i u
  exact View.compact_extract _ py pz

end ThinMatmul.BudgetTransfer.Flat
