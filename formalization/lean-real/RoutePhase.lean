import ChainRoutePhase
import RouteLayer

namespace ThinMatmul.ReaderPolicy.Setup
open BlockVariance BlockVariance.Reader ReaderResidue
open scoped Classical
open LiveCap.Inventory (zero_term)
noncomputable section
variable {R : Type} [Lean.Grind.CommRing R] {N : ℕ} {l : List (Reader R N)}
    {a : Reader R N} (S : Setup l) (i : Cursor a l) (q : Word l)
    (v : PackedHistory.History S.batches) (t : ℕ)
local instance (a : Reader R N) : DecidableEq (Sigma (Window.Point a.shape)) := a.eq

theorem earlier_at (x y : Local a)
    (ok : S.earlier i v (t+1) x.1)
    (nz : S.atTime q t i (Layer.delta x) y ≠ 0) :
    S.earlier i v t y.1 := by
  intro j hj
  have equal : y.1 j = x.1 j := by
    unfold atTime at nz
    split at nz
    · rename_i h
      let k : Fin a.m := ⟨t,h⟩
      exact ((S.select i k q).routed y x nz).1 j (show j ≠ k by
        intro h; subst j; exact (Nat.lt_irrefl t hj).elim) |>.symm
    · have eq : y = x := Classical.byContradiction fun ne => nz (ite_eq_right ne)
      rw [eq]
  rw [equal]
  exact ok j (by omega)

theorem present_at (x y : Local a)
    (present : S.present i q (t+1) x)
    (nz : S.atTime q t i (Layer.delta x) y ≠ 0) :
    S.present i q t y := by
  cases e : (S.station i q t y.1).chart.get y.2 with
  | some z => exact ⟨z,(S.station i q t y.1).chart.right _ _ e⟩
  | none =>
    have eq : S.atTime q t i (Layer.delta x) y = Layer.delta x y := by
      unfold atTime
      split
      · rename_i h
        let k : Fin a.m := ⟨t,h⟩
        have miss : (S.station i q t y.1).Miss y.2 := e
        rw [S.station_eq i q t _ k (by simp [k])] at miss
        exact Snapshot.idle _ _ _ k y.2 miss (Layer.delta x)
      · rfl
    have same : y = x := Classical.byContradiction fun ne => nz (eq.trans (ite_eq_right ne))
    subst x
    obtain ⟨j,hit⟩ := present
    have miss : (S.station i q (t+1) y.1).chart.get y.2 = none :=
      Snapshot.stays (S.full i q) (S.full_fits i q) y.1 t (t+1) y.2 e (by omega)
    rw [← hit,Chart.left] at miss
    contradiction

private theorem index_bound {b : Reader R N} (j : Cursor b l) : j.index < l.length := by
  induction j with
  | here => exact Nat.succ_pos _
  | later a _ ih => exact Nat.succ_lt_succ ih

theorem phase_at (x y : Space l) [DecidableEq (Space l)]
    (ok : S.Phase q v (t+1) x) (nz : S.layer q t (Layer.delta x) y ≠ 0) :
    S.Phase q v t y := by
  intro a i
  rw [S.layer_entry] at nz
  let z : Fin l.length := ⟨i.index,index_bound i⟩
  have atI : S.atTime q t i (Layer.delta (i.read x)) (i.read y) ≠ 0 := by
    have live := fun h => nz (zero_term _ z h)
    have eq : i.index = (Cursor.fromFin l z).index := (Cursor.index_fromFin l z).symm
    suffices ∀ {b : Reader R N} (j : Cursor b l), i.index = j.index →
        S.atTime q t j (Layer.delta (j.read x)) (j.read y) ≠ 0 →
        S.atTime q t i (Layer.delta (i.read x)) (i.read y) ≠ 0 from
      this _ eq live
    intro b j ht
    obtain ⟨rfl,rfl⟩ := i.equal j ht
    exact id
  exact ⟨S.earlier_at i q v t _ _ (ok i).1 atI,S.present_at i q t _ _ (ok i).2 atI⟩

end
end ThinMatmul.ReaderPolicy.Setup
