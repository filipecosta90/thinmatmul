import PlaceWireEquality

/-! Replace the unpriced non-history equality in the physical room
lookup. Both comparisons are implemented, and the resulting source
is exactly the one used by liftRooms. -/
set_option autoImplicit false
set_option maxHeartbeats 880000
namespace ThinMatmul.ChainRows.Prefix.HistoryCost.WireCost
open PackedHistory (History Batch)
open MultiState (Coord schedule)
open IntegralAlgebra.VectorBranch (On)
open LiveCap.Computed.Unrank
open SingleRun (ranks)
variable {l : List Batch} {s I U V : ℕ} {X : Type} {xs : List X}
    {f : Fin s → ℕ} {x : History l}

def pairEq (u v : Source x (schedule I U V f)) : Invoice Bool :=
  let a := compareRanks u.1.val v.1.val
  let b := equal u.2.val v.2.val
  ⟨a.value && b.value,tariff a+b.bits+8⟩

theorem pairEq_ok (u v : Source x (schedule I U V f)) : (pairEq u v).value = true ↔ u = v := by
  rw [← compare_ok 0]
  simp only [pairEq,compare,Bool.and_eq_true,equal_ok,decide_eq_true_eq]

theorem pairEq_cost (u v : Source x (schedule I U V f)) :
    (pairEq u v).bits ≤
      (8*height l+2)*(2*height l+1)^2 + equalFee s (schedule I U V f).length.log2 + 8 := by
  have c : l.length ≤ height l := by unfold height;omega
  exact Nat.add_le_add_right (Nat.add_le_add ((compare_price u.1.val v.1.val).trans
      (Nat.mul_le_mul_right _ (by omega)))
    (equal_cost (small_of_mem u.2.property) (small_of_mem v.2.property))) _

def locateRow (xs : List X) (z : Source x (schedule I U V f)) : Invoice (Option (On xs)) :=
  let t := table x
  let w := (schedule I U V f).attach
  let source := t.value.flatMap (fun i => w.map (Sigma.mk i))
  let target := xs.attach
  let result := probe pairEq z source target
  ⟨result.value,tariff t + 10*(t.value.length + w.length + source.length + target.length + 1)
    + result.bits⟩

theorem locateRow_ok [DecidableEq X] [DecidableEq (Coord I U V s)]
    (ok : Room l xs (schedule I U V f)) (hx : xs.Nodup)
    (z : Source x (schedule I U V f)) :
    (locateRow xs z).value = some
      (serial (columns x (schedule I U V f)) (keys xs) (ok _) z) ∧
    (locateRow xs z).bits ≤ rowPrice (height l) (ranks l) xs.length (schedule I U V f).length
      (equalFee s (schedule I U V f).length.log2) := by
  let ys := schedule I U V f
  have hy : ys.Nodup := MultiState.schedule_nd ..
  constructor
  · simp only [locateRow,table_eq]
    exact probe_serial pairEq pairEq_ok z (columns x ys) (keys xs)
      (columns_nd _ hy) hx.attach (ok _)
  · have c : ((table x).value.flatMap (fun i => ys.attach.map (Sigma.mk i))).length ≤ xs.length := by
      rw [table_eq]
      exact fits x ok hy
    have a : (table x).value.length ≤ ranks l := by rw [table_eq]; exact choices_size _
    unfold ys at c
    simp only [locateRow,rowPrice,List.length_attach]
    refine Nat.add_le_add (Nat.add_le_add (table_price _) (Nat.mul_le_mul_left _ ?_))
      ((probe_cost _ pairEq_cost _ _ _).trans (Nat.add_le_add_left (Nat.mul_le_mul_right _ c) _))
    omega

variable {A S : Type} [DecidableEq X] [DecidableEq (Coord I U V s)]
    {p : A → History l} {d q k : ℕ}
    {src : Cells d A xs ↪ S}

def extendRow (ok : Room l xs (schedule I U V f)) (hx : xs.Nodup)
    (prev : Getter src q) (read : Getter p k) :
    Getter (liftRooms ok p src)
      (q+k+rowPrice (height l) (ranks l) xs.length (schedule I U V f).length
        (equalFee s (schedule I U V f).length.log2)+16) := by
  let pair := fun z : Cells d (More p) (schedule I U V f) =>
    let v := read.get z.2.1.1
    let h : IntegralAlgebra.VectorBranch.Selected 0 v.value :=
      ⟨z.2.1.2.val,by rw [show v.value = p z.2.1.1 from read.correct _]; exact z.2.1.2.property⟩
    (⟨h,z.2.2⟩ : Source v.value (schedule I U V f))
  let loc := fun z => locateRow xs (pair z)
  have eq (z) : (loc z).value = some
      (serial (columns (p z.2.1.1) (schedule I U V f)) (keys xs) (ok _)
        (⟨z.2.1.2,z.2.2⟩ : Source (p z.2.1.1) (schedule I U V f))) := by
    have move : ∀ {x y : History l} (_e : x = y) (t : Source y (schedule I U V f)),
        (locateRow xs (x:=x) (⟨⟨t.1.val,by rw [_e];exact t.1.property⟩,t.2⟩ :
          Source x (schedule I U V f))).value =
        some (serial (columns y (schedule I U V f)) (keys xs) (ok _) t) := by
      intro x y e t
      cases e
      exact (locateRow_ok ok hx _).1
    exact move (read.correct _) (⟨z.2.1.2,z.2.2⟩ : Source (p z.2.1.1) (schedule I U V f))
  let parent := fun z => prev.get
    (z.1,z.2.1.1,(loc z).value.get (by rw [eq];rfl))
  refine ⟨fun z => ⟨(parent z).value,(parent z).bits + (read.get z.2.1.1).bits +
      (loc z).bits + 16⟩,?_,?_⟩
  · intro z
    dsimp only [parent]
    rw [prev.correct]
    simp only [eq,Option.get_some]
    rfl
  · intro z
    exact Nat.add_le_add_right (Nat.add_le_add
      (Nat.add_le_add (prev.bound _) (read.bound _))
      (locateRow_ok ok hx (pair z)).2) _

end ThinMatmul.ChainRows.Prefix.HistoryCost.WireCost
