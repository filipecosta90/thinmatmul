import ChainRouteRecord

/-! Read one active split from the two physical addresses. The
result contains the local coordinates before and after the split
on both shared axes. -/
namespace ThinMatmul.LiveCap.Inventory
open BlockVariance BlockVariance.Reader ReaderResidue ReaderPolicy
open ReaderPolicy.Shared
open PackedHistory (History execute)
noncomputable section
variable {R : Type} [Lean.Grind.CommRing R] {N : ℕ} {l : List (Reader R N)}
    {a : Reader R N} {S : Setup l} {i : Cursor a l} {q : Word l}
    {v : History S.batches} {k : Fin a.m} {f : Frame ℕ}
    {M M' : ℕ} {U U' : Bool → ℕ} {x y : Space l} {bit : Bool}

structure Visit.Ledger {t : ℕ} (z : Visit S q x y t i bit)
    (v : History S.batches) (f : Frame ℕ) (M M' : ℕ) (U U' : Bool → ℕ) : Prop where
  base : z.choice.base = S.current i q t
  swap : z.choice.other = (front S.leg i.index S.policy v t != axis f.batch)
  shift : z.choice.toChoice.active.site.h = S.shift f i.index
  old : z.old = (i.read y).1
  new : z.new = (i.read x).1
  input : z.src.2.2.val.val = M
  output : z.dst.2.2.val.val = M'
  pre : z.src.1.val = U (axis f.batch)
  preOther : z.src.2.1.val = U (!axis f.batch)
  post : z.dst.1.val = U' (axis f.batch)
  postOther : z.dst.2.1.val = U' (!axis f.batch)

theorem visit_exact (valid : S.Valid q v)
    (orientation : S.other = change S.leg S.policy)
    (clock : S.layout.time i k = k.val)
    (hit : ideal S.policy v [] k.val = some f) (read : f.reads S.leg i.index)
    (rank : decide (i.index ∈ (execute S.policy v)[k.val]?.getD []) = bit)
    (room : S.Room i k f (S.current i q k.val))
    (inp : S.Records i q v k.val (i.read y) M U)
    (out : S.Records i q v (k.val+1) (i.read x) M' U') :
    ∃ z : Visit S q x y k.val i bit, z.Ledger v f M M' U U' := by
  let c := S.safe i k f (S.current i q k.val) room
  have src := (S.exact_source i k q v valid f).mpr ⟨by rw [clock];exact hit,read⟩
  have ok : S.pick i k q = some c := S.live i k q f src room
  have post := S.earlier_shrink i v _ out.1 (Nat.le_succ _)
  have b : ((i.read x).1 k).1 = bit := by
    rw [← rank,Bool.eq_iff_iff,decide_eq_true_eq,← clock]
    exact out.1 k (Nat.lt_succ_self _) f (by rw [clock];exact hit) read
  have enter := (S.earlier_pick i q v valid k _ inp.1).trans ok
  have exit := (S.earlier_pick i q v valid k _ post).trans ok
  have a₀ := inp.2
  have a₁ := out.2
  rw [S.station_eq i q _ _ k (Nat.le_succ _)] at a₀
  rw [S.station_eq i q _ _ k (Nat.le_refl _)] at a₁
  obtain ⟨u,put,mono,first,last⟩ := Snapshot.before _ _ _ _ _ _ c enter a₀
  obtain ⟨w,send,mono',first',last'⟩ := Snapshot.after _ _ _ _ _ _ c exit a₁ b
  have swap : c.other = (front S.leg i.index S.policy v k.val != axis f.batch) := by
    change S.other f _ = _
    rw [orientation,change_eq _ _ _ _ _ _ hit]
  have next : front S.leg i.index S.policy v (k.val+1) = axis f.batch :=
    (remember_succ S.leg i.index S.policy v [] k.val f hit false).trans (ite_eq_left read)
  refine ⟨⟨k.isLt,c,(i.read y).1,(i.read x).1,congrArg (Option.map Safe.toChoice) enter,
    congrArg (Option.map Safe.toChoice) exit,u,w,?_,?_,b⟩,
    rfl,swap,rfl,rfl,rfl,mono,mono',?_,?_,?_,?_⟩
  · exact congrArg (Sigma.mk (i.read y).1) put.symm
  · exact congrArg (Sigma.mk (i.read x).1) send.symm
  · refine first.trans (congrArg U ?_); rw [swap]; cases front S.leg i.index S.policy v k.val <;> simp
  · refine last.trans (congrArg U ?_); rw [swap]; cases front S.leg i.index S.policy v k.val <;> simp
  · refine first'.trans (congrArg U' ?_); rw [next]; simp
  · refine last'.trans (congrArg U' ?_); rw [next]; simp

end
end ThinMatmul.LiveCap.Inventory
