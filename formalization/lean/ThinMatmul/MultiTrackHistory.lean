import ThinMatmul.MultiTrackBatch

/-! Every safe history costs at most two passes per batch on each leg.
The terminal crop is a single partial coordinate map. -/
namespace ThinMatmul.MultiState
open Lean.Grind ThinMatmul.MultiTensor ThinMatmul.MultiTerminal
universe u
variable {K : Type u} [Field K] {s L P A d b k : Nat} {G H : Config s}

theorem transport {B C B' C' : Tensor K} (u : B = B') (v : C = C') {n : Nat}
    {f : Restriction B' C'} (h : Tracked L P A n f) :
    Tracked L P A n (B := B) (C := C) (by rw [u,v]; exact f) := by
  cases u; cases v
  exact h

theorem History.track (f : History K G H) (h : f.Safe L P A) :
    Tracked L P A (2*f.count) f.run := by
  induction f with
  | stay G =>
    open scoped Classical in
      exact Tracked.pass (G.distinct (K := K))
  | batch π rest hp size q distinct w S =>
    exact Tracked.batch π h hp size q distinct w S
  | thenDo f g ih jh =>
    rw [Safe] at h
    rw [run,count]
    exact ((ih h.1).comp (jh h.2)).cost (by omega)
  | turn f ih =>
    rw [run,count]
    exact transport (Config.tensor_turn _) (Config.tensor_turn _) (ih h).cycle
  | reflect f ih =>
    rw [run,count]
    have a := Tracked.swapIn (s := s) (K := K) (L := L) (P := P) (A := A) (c := 0)
    have b := Tracked.swapOut (s := s) (K := K) (L := L) (P := P) (A := A) (c := 0)
    exact ((a _).comp ((ih h).mirror.comp (b _))).cost (by omega)

theorem crop_runs (G : Config s) (hd : d ≤ G.copies) (hx : b ≤ G.xy) (hz : b ≤ G.zx)
    (hk : k ≤ G.yz)
    (pos : ∀ i, 0 < (G.factors i).x ∧ 0 < (G.factors i).y ∧ 0 < (G.factors i).z) :
    Runs L P A 0 (Copies.schedule d b b).entries (G.tensor K).xs
      (crop (K := K) G hd hx hz hk pos).maps.left := by
  apply Runs.wire (MultiTerminal.schedule_nd d b b) (MultiTerminal.X G hd hx hz)
  intro x _ y _ h
  simp only [MultiTerminal.X,Prod.mk.injEq] at h
  exact Prod.ext (Fin.ext (congrArg (@Fin.val G.copies) h.1))
    (Prod.ext (Fin.ext (congrArg (@Fin.val G.zx) h.2.2.1))
      (Fin.ext (congrArg (@Fin.val G.xy) h.2.1)))

theorem History.first (f : History K G H) (h : f.Safe L P A)
    (hd : d ≤ H.copies) (hx : b ≤ H.xy) (hz : b ≤ H.zx) (hk : k ≤ H.yz)
    (pos : ∀ i, 0 < (H.factors i).x ∧ 0 < (H.factors i).y ∧ 0 < (H.factors i).z) :
    Runs L P A (2*f.count) (Copies.schedule d b b).entries (G.tensor K).xs
      (f.run.thenDo (crop H hd hx hz hk pos)).maps.left :=
  ((crop_runs H hd hx hz hk pos).comp (f.track h).left).weaken (Nat.le_refl _) (by omega)

end ThinMatmul.MultiState
