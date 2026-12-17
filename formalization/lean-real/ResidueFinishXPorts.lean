import ResidueFinishXPrinted

/-! A physical column is loaded and released at the same interleaved
position. Its two surrounding maps need only the original source and
destination ordinals, and the common physical position. -/
set_option autoImplicit false
set_option maxHeartbeats 1100000
set_option maxRecDepth 6900
namespace ThinMatmul.IntegralAlgebra.Modular.Expr.Select.Numeric
open SpareCopies Initial.Replay
open Population (ell)
open ColumnX (Good Address Slot port encode volume padded)
variable {M n d b N h : ℕ} {hm : 0 < M} {B : Type}

theorem unpad_position (l : Axes hm) (u : addresses h (SpareCopies.digits l))
    (x : coords l) (z : cells (h+1) l) :
    Initial.unpad h l z = some (position h l u x) ↔
    z = position (h+1) l (widen h _ u) x := by
  induction l with
  | nil => change Unit at z; cases z; exact iff_of_true rfl rfl
  | cons a l ih =>
    change Fin h × addresses h (SpareCopies.digits l) at u
    change a.idx × coords l at x
    change (Fin (h+1) × a.idx) × cells (h+1) l at z
    change (if ha : z.1.1.val < h then (Initial.unpad h l z.2).map
      (fun w => (((⟨z.1.1.val,ha⟩ : Fin h),z.1.2),w)) else none) =
      some ((u.1,x.1),position h l u.2 x.2) ↔ z = ((u.1.castSucc,x.1),position (h+1) l
        (widen h _ u.2) x.2)
    simp only [Prod.ext_iff,Fin.ext_iff,Fin.val_castSucc]
    split
    · rw [← ih]
      cases e : Initial.unpad h l z.2 <;>
        simp [Fin.ext_iff,and_assoc]
    · have a := u.1.isLt
      simp only [reduceCtorEq,false_iff]
      intro eq; have h := eq.1.1
      omega

private theorem lookup_some {S T : Type} (f : S → T) (inj : Function.Injective f) (x : S) (y : T) :
    Initial.lookup f y = some x ↔ f x = y := by
  constructor
  · unfold Initial.lookup
    split
    · rename_i e
      intro h
      rw [← Option.some.inj h]
      exact e.choose_spec
    · simp
  · rintro rfl; exact ColumnX.lookup_image f inj x

variable (l : Axes hm) (a : Decisions l) (hn : 513 ≤ n)
    (q : Good n l) (fit : l.length ≤ d*ell n^2) (e : B ≃ Fin b)
    (src dst : Address l B n d ↪ Fin N)

theorem input_iff (y : Slot l n d b) (i : Fin N) :
    ColumnX.getInput l a hn q fit e src y = some i ↔
    ∃ x, port l hn fit e x = y ∧ src x = i := by
  rw [ColumnX.getInput_eq,ColumnX.input,Option.bind_eq_some_iff]
  constructor
  · rintro ⟨z,eq,w⟩
    obtain ⟨x,hx,v⟩ := Option.map_eq_some_iff.mp w
    have h := (lookup_some _ (ColumnX.encode_inj l hn fit e) _ _).mp hx
    refine ⟨x,?_,v⟩
    unfold port
    dsimp only
    have g : (ColumnX.encode l hn fit e x).2.2.2 = x.2.2 := rfl
    rw [← g,h]
    refine Prod.ext rfl (Prod.ext rfl ?_)
    exact ((unpad_position _ _ _ _).mp (eq.trans (congrArg some (position_unpack _ z).symm))).symm
  · rintro ⟨x,rfl,rfl⟩
    let v := ColumnX.encode l hn fit e x
    refine ⟨position _ _ v.2.2.1 x.2.2,(unpad_position _ _ _ _).mpr rfl,?_⟩
    refine Option.map_eq_some_iff.mpr ⟨x,?_,rfl⟩
    rw [lookup_some _ (ColumnX.encode_inj l hn fit e),unpack_position]
    rfl

theorem output_iff (i : Fin N) (y : Slot l n d b) :
    ColumnX.getOutput l a hn q fit e dst i = some y ↔
    ∃ x, dst x = i ∧ port l hn fit e x = y := by
  rw [ColumnX.getOutput_eq,ColumnX.output,Option.map_eq_some_iff]
  simp only [lookup_some dst dst.injective]

end ThinMatmul.IntegralAlgebra.Modular.Expr.Select.Numeric
