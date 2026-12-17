import ChainRoutePrefix

/-! One prefix function for every residue and held integer. Invalid
prefixes can be queried by the plan; only valid ones are used by a
physical split. -/
namespace ThinMatmul
open ReaderPolicy PackedHistory

namespace ReaderPolicy.Shared
variable {bs : List Batch}

def planned (n : Nat) (P : Policy Nat bs) (d : Parameters) (past : List Nat)
    (i : Nat) (z : Bool) :=
  let v := follow 0 i z d P past.reverse 0 (n^92)
  max (n^91) (min (n^94) v)

theorem planned_limits (n : Nat) (hn : 0 < n) (P : Policy Nat bs) (d : Parameters)
    (past : List Nat) (i : Nat) (z : Bool) :
    n^91 ≤ planned n P d past i z ∧ planned n P d past i z ≤ n^94 :=
  ⟨Nat.le_max_left _ _,Nat.max_le.mpr
    ⟨Nat.pow_le_pow_right hn (by decide),Nat.min_le_left _ _⟩⟩

end ReaderPolicy.Shared

namespace RunClock.Config
open Lean.Grind BlockVariance BlockVariance.Reader
open ReaderPolicy.DyadicBlock ReaderPolicy.Shared
open ReaderResidue (Shape)
universe u
variable {s b : Nat} {c : Counts} (a : Config)
    (K : Type u) [CommRing K] (b₀ r : Nat) (hn : 4 ≤ a.n) (hr : 2^b ≤ a.n)
    (ps : List (Shape a.n)) (w : State s c) (held : Held)
    (short : r ≤ Population.ell a.n) (size : ps.length = s)
    (entry : ∀ z ∈ ps, Entry b b₀ r z) (large : ∀ z ∈ ps, a.n^92 ≤ least z)

include short size entry large in
theorem planned_width {x : Reader K a.n} (i : Cursor x (a.readers K b₀ r hn hr ps))
    (q : Word (a.readers K b₀ r hn hr ps)) (v : History (a.routed K b₀ r hn hr ps w held).batches)
    (valid : (a.routed K b₀ r hn hr ps w held).Valid q v)
    (t : Nat) (le : t ≤ x.m) (z : Bool) :
    let S := a.setup K b₀ r hn hr ps w held
    planned a.n S.policy (params (Dual.alphabet b (bandList b₀ r) hr))
      ((ranks v).take t).reverse i.index z = S.width i q v t z := by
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
  rw [eqp] at eq
  have lim := a.routed_limits K b₀ r hn hr ps w held short entry large i q v t le z
  dsimp only [planned]
  rw [List.reverse_reverse]
  have u := congrArg (fun v => max (a.n^91) (min (a.n^94) v)) eq.symm
  exact u.trans ((congrArg (max (a.n^91)) (Nat.min_eq_right lim.2)).trans (Nat.max_eq_right lim.1))

end RunClock.Config
end ThinMatmul
