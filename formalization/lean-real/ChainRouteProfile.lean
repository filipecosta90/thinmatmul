import ChainRouteInventory

/-! Connecting an entire width inventory to every root of every
residue of the adaptive reader. The profile does not use the held
integer or any future ranks. -/
namespace ThinMatmul.RunClock.Config
open Lean.Grind BlockVariance BlockVariance.Reader
open ReaderPolicy ReaderPolicy.DyadicBlock ReaderPolicy.Shared
open ReaderResidue (Shape)
open PackedHistory (History numbers)
open LiveCap.Inventory (profile)
universe u
variable {s b : Nat} {c : Counts} (a : Config)
    (K : Type u) [Lean.Grind.CommRing K] (b₀ r : Nat) (hn : 4 ≤ a.n) (hr : 2^b ≤ a.n)
    (ps : List (Shape a.n)) (w : State s c) (held : Held)
    (short : r ≤ Population.ell a.n) (size : ps.length = s)
    (entry : ∀ z ∈ ps, Entry b b₀ r z) (large : ∀ z ∈ ps, a.n^92 ≤ least z)

noncomputable abbrev widths (b₀ r : Nat) (hr : 2^b ≤ a.n) (w : State s c)
    (v : History (a.batches (itinerary b b₀ r) c)) (t : Nat) (z : Bool) :=
  profile a.n s (PackedLink.natural (a.policy (itinerary b b₀ r) w))
    (params (Dual.alphabet b (bandList b₀ r) hr)) v t z

include short size entry large in
theorem profile_width {x : Reader K a.n} (i : Cursor x (a.readers K b₀ r hn hr ps))
    (q : Word (a.readers K b₀ r hn hr ps)) (v : History (a.routed K b₀ r hn hr ps w held).batches)
    (valid : (a.routed K b₀ r hn hr ps w held).Valid q v)
    (t : Nat) (le : t ≤ x.m) (z : Bool) (root : Fin s) (atRoot : i.index = root.val) :
    a.widths b₀ r hr w v t z root = (a.setup K b₀ r hn hr ps w held).width i q v t z := by
  let S := a.setup K b₀ r hn hr ps w held
  have guard := (a.routed_guard K b₀ r hn hr ps w held short size entry i).1 q
  have eqp : params x.D = params (Dual.alphabet b (bandList b₀ r) hr) := by
    obtain ⟨_,_,rfl⟩ := List.mem_map.mp (occurs K i)
    rfl
  have few : t ≤ S.batches.length := by
    have ticks := Dual.make_ticks K b (bandList b₀ r) (by omega : 2 ≤ a.n) hr ps i
    exact Nat.le_trans le (Nat.le_of_eq (ticks.trans (a.ticks_exact (c:=c) b₀ r).symm))
  have init : ((x.shape (i.label q)).orient z).v = a.n^92 := by
    have h := a.adequate K b₀ r hn hr ps short entry large i q
    have upper : cap (x.shape (i.label q)) ≤ a.n^92 := by
      obtain ⟨z,hz,rfl⟩ := List.mem_map.mp (occurs K i)
      exact (entry z hz).2.2
    exact Nat.le_antisymm (Nat.le_trans (orient_le _ _).1 upper)
      (Nat.le_trans h.1 (least_le _ _).1)
  have eq := S.width_eq_follow i q v rfl valid guard z _ init t le few
  rw [eqp,atRoot] at eq
  exact eq.symm

include short hn in
theorem profile_limits (v : History (a.batches (itinerary b b₀ r) c))
    (t : Nat) (le : t ≤ ticks b (bandList b₀ r)) (z : Bool) (root : Fin s) :
    a.n^91 ≤ a.widths b₀ r hr w v t z root ∧ a.widths b₀ r hr w v t z root ≤ a.n^94 := by
  let ts := List.replicate s (⟨0,ReaderResidue.stride_pos b b₀⟩ : Fin (ReaderResidue.stride b b₀))
  let ps := entries b₀ r hn hr short ts
  have size : ps.length = s := by simp [ps,entries,ts]
  have large : ∀ z ∈ ps, a.n^92 ≤ least z := by
    intro z hz
    obtain ⟨_,_,rfl⟩ := List.mem_map.mp hz
    exact Nat.le_min.mpr ⟨Nat.le_refl _,Nat.le_refl _⟩
  let hold := ReaderPolicy.decode 4 (numbers 4 PackedHistory.empty v 0)
  let S := a.routed Int b₀ r hn hr ps w hold
  let q := S.layout.encoded S.policy v
  have good : S.Valid q v :=
    S.valid_encoded (B:=4) (by decide) PackedHistory.empty v rfl (a.covers Int b₀ r hn hr ps w size v)
  have index : root.val < (a.readers Int b₀ r hn hr ps).length := by
    rw [Dual.make_size,size]; exact root.isLt
  obtain ⟨x,i,eq⟩ := atIndex _ _ index
  have bounded := le.trans_eq (Dual.make_ticks Int b (bandList b₀ r)
    (by omega : 2 ≤ a.n) hr ps i).symm
  have entry := entries_ok b₀ r hn hr short ts
  rw [a.profile_width Int b₀ r hn hr ps w hold short size entry large i q v good t bounded z root eq]
  exact a.routed_limits Int b₀ r hn hr ps w hold short entry large i q v t bounded z

end ThinMatmul.RunClock.Config
