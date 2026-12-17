import ChainRouteDistinct
import RouteSpectators

/-! The physical position after a prefix needs the class only at
active, earlier readers. The unused digits are completely arbitrary. -/
namespace ThinMatmul.ReaderPolicy.Setup
open BlockVariance BlockVariance.Reader ReaderResidue
open PackedHistory (History execute)
noncomputable section
variable {R : Type} [Lean.Grind.CommRing R] {N : ℕ} {l : List (Reader R N)}
    {a : Reader R N} (S : Setup l) (i : Cursor a l) (q : Word l)
    (v : History S.batches) (t : ℕ)

def earlier (x : a.D.Labels) :=
  ∀ j : Fin a.m, j.val < t → ∀ f, ideal S.policy v [] (S.layout.time i j) = some f →
    f.reads S.leg i.index →
    ((x j).1 = true ↔ i.index ∈ (execute S.policy v)[S.layout.time i j]?.getD [])

def station (x : a.D.Labels) :=
  Snapshot.atTime (S.full i q) (S.full_fits i q) x t

def present (x : Local a) :=
  ∃ p, (S.station i q t x.1).chart.put p = x.2

def Phase (x : Space l) :=
  ∀ {a} (i : Cursor a l), S.earlier i v t (i.read x).1 ∧ S.present i q t (i.read x)

theorem station_eq (x : a.D.Labels) (k : Fin a.m) (le : t ≤ k.val+1) :
    S.station i q t x = Snapshot.atTime (S.history i k q) (S.fits i k q) x t :=
  Snapshot.agree _ _ _ _ _ _ (fun j hj => (S.restriction i k q j _ (by omega)).symm)

theorem station_now (x : a.D.Labels) (le : t ≤ a.m) :
    (S.station i q t x).now = S.current i (i.replace q x) t := by
  cases t with
  | zero => rw [current,Cursor.label_replace]; rfl
  | succ t =>
    let k : Fin a.m := ⟨t,le⟩
    rw [S.station_eq i q _ x k (Nat.le_refl _)]
    exact S.history_current i k q x _ (Nat.le_refl _)

theorem earlier_shrink {t u : ℕ} (x : a.D.Labels)
    (ok : S.earlier i v u x) (le : t ≤ u) : S.earlier i v t x :=
  fun j hj => ok _ (by omega)

variable (valid : S.Valid q v) (k : Fin a.m) (x : a.D.Labels)
    (prior : S.earlier i v k.val x)

include valid prior

theorem earlier_source : S.source i k (i.replace q x) = S.source i k q := by
  unfold source
  rw [S.aligned_frame i k q v valid x prior _ (Nat.le_refl _),S.exact_frame q v valid]

omit prior in
theorem earlier_current (atTime : S.earlier i v t x) (time : t ≤ a.m) :
    S.current i (i.replace q x) t = S.current i q t := by
  suffices ∀ n ≤ t, S.current i (i.replace q x) n = S.current i q n from this _ (by omega)
  intro n
  induction n with
  | zero => intro _; exact S.entry i _ _
  | succ n ih =>
    intro le
    let j : Fin a.m := ⟨n,by omega⟩
    change S.current i _ (j.val+1) = S.current i _ (j.val+1)
    rw [S.advance,S.advance,Cursor.label_replace]
    have e : S.current i (i.replace q x) j.val = S.current i q j.val := ih (by omega)
    have src := S.earlier_source i q v valid j x (S.earlier_shrink i v x atTime (show j.val ≤ t by change n ≤ t; omega))
    unfold pick test
    rw [src,e]
    cases h : S.source i j q with
    | none => rfl
    | some f =>
      obtain ⟨hit,read⟩ := (S.exact_source i j q v valid f).mp h
      have cls : (x j).1 = (i.label q j).1 := Bool.eq_iff_iff.mpr
        ((atTime j le f hit read).trans (S.exact_class i j q v valid f h).symm)
      rw [cls]

theorem earlier_pick : (S.history i k q).pick k x = S.pick i k q := by
  rw [S.restriction i k q _ _ (by omega)]
  change S.pick i k (i.replace q x) = _
  unfold pick test
  rw [S.earlier_source i q v valid k x prior,S.earlier_current i q v k.val valid x prior (Nat.le_of_lt k.isLt)]

theorem earlier_select : (S.rounds i k q).select x = (S.pick i k q).map Safe.toChoice :=
  congrArg (Option.map Safe.toChoice) (S.earlier_pick i q v valid k x prior)

end
end ThinMatmul.ReaderPolicy.Setup
