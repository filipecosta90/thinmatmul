import ChainRouteOrigins
import ChainRouteReach

/-! Simultaneous identification of the final shape on every root.
The prescribed monomial lies in the final residue, and both dot widths
are the ones computed from the completed ranks. -/
namespace ThinMatmul.RunClock.Config
open BlockVariance BlockVariance.Reader ReaderPolicy ReaderPolicy.Shared
open ReaderPolicy.DyadicBlock ReaderResidue
open PackedHistory (History)
universe u
variable {s b : Nat} {c : Counts} (a : Config)
    (K : Type u) [Lean.Grind.CommRing K] (b₀ r : Nat) (hn : 4 ≤ a.n) (hr : 2^b ≤ a.n)
    (w : State s c) (held : Held) (short : r ≤ Population.ell a.n)
    (v : History (a.batches (itinerary b b₀ r) c))
    (M : Fin s → Fin (2^b₀))

noncomputable abbrev order (j : Fin s) :=
  front 0 j.val (PackedLink.natural (a.policy (itinerary b b₀ r) w)) v (ticks b (bandList b₀ r))

noncomputable abbrev finalWidths (b₀ r : Nat) (hr : 2^b ≤ a.n) (w : State s c)
    (v : History (a.batches (itinerary b b₀ r) c)) :=
  a.widths b₀ r hr w v (ticks b (bandList b₀ r))

variable {x : Reader K a.n} (i : Cursor x (a.ports K b₀ r hn hr w short v M))

theorem terminal (q : Word (a.ports K b₀ r hn hr w short v M))
    (ok : (a.landing K b₀ r hn hr w held short v M).Valid q v) :
    let p := ((a.landing K b₀ r hn hr w held short v M).charts q i).now
    let j := a.number K b₀ r hn hr w short v M i
    p.L = 2^b₀ ∧ label p.positive (M j).val = p.t ∧
      ∀ z, (p.orient (a.order b₀ r w v j != z)).v = a.finalWidths b₀ r hr w v z j := by
  let S := a.landing K b₀ r hn hr w held short v M
  let ps := a.starts b₀ r hn hr w short v M
  let j := a.number K b₀ r hn hr w short v M i
  have size := a.starts_size b₀ r hn hr w short v M
  have entry := a.starts_entry b₀ r hn hr w short v M
  have large := a.starts_large b₀ r hn hr w short v M
  have guard := a.routed_guard K b₀ r hn hr ps w held short size entry i
  have exact := a.starts_exact K b₀ r hn hr w short v M i q
  have len : x.m = ticks b (bandList b₀ r) :=
    Dual.make_ticks K b (bandList b₀ r) (by omega : 2 ≤ a.n) hr ps i
  change (S.snapshot i q x.m).now.L = _ ∧
    label (S.snapshot i q x.m).now.positive (M j).val = (S.snapshot i q x.m).now.t ∧
    ∀ z, ((S.snapshot i q x.m).now.orient (a.order b₀ r w v j != z)).v = _
  rw [S.final_shape i q]
  refine ⟨guard.2 q v ok,?_,?_⟩
  · have h := S.residue i q v rfl ok (guard.1 q) (a.origin b₀ r w v M j)
      (by rw [exact]; rfl) (by rw [exact]; rfl) x.m (Nat.le_refl _)
    let perm := twists (stride b b₀) (choice 0 S.policy v j.val) (ticks b (bandList b₀ r))
    have endpt : (S.current i q x.m).t.val = (label (stride_pos b b₀) (M j).val).val := by
      refine h.2.trans ?_
      rw [len]
      exact congrArg Fin.val (perm.right _)
    apply Fin.ext
    rw [endpt]
    exact congrArg ((M j).val % ·) h.1
  · intro z
    have h := a.profile_width K b₀ r hn hr ps w held short size entry large i q
      v ok x.m (Nat.le_refl _) z j rfl
    unfold Setup.width at h
    rw [len] at h
    rw [len]
    exact h.symm

end ThinMatmul.RunClock.Config
