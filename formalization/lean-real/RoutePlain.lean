import RouteHeights

/-! On a batch holding the first leg, neither reader requires the
directional basis. The same routed frame can use the ordinary lift
and decoder. This includes the fourth position of each clock pair. -/
namespace ThinMatmul.PackedBranch.Parallel.Method
open ReaderSwap (p)
variable {n : ℕ} {j : Job}

def held (K : Type) [Lean.Grind.CommRing K] (hn : 0 < n)
    (count : p true n = j.p+1) : Method K j :=
  let pos : 0 < p true n := count.symm ▸ Nat.succ_pos _
  let size : p true n*j.r = j.b+j.c+j.a := by rw [count,j.size]
  let d := plainOut K (n+1) pos (show j.b+j.a ≤ p true n*j.r by omega)
  ⟨true,n,hn,count,⟨pos,size,plainAt K (n+1) pos (by omega),d.val,d.property⟩⟩

end ThinMatmul.PackedBranch.Parallel.Method

namespace ThinMatmul.IntegralAlgebra.VectorBranch.Routed
open ReaderSwap (p)
open PackedBranch PackedBranch.Parallel
noncomputable section
variable {m n N : ℕ} {hm : 0 < m} {j : Job}

theorem held (hn : 0 < n) (count : p true n = j.p+1)
    (w : ℕ) (hN : 513 ≤ N) (small : j.p+1 ≤ N^2) :
    Heights (N^29) (Method.held (K hm) hn count) w := by
  apply routed _ _ _ _ (sizePrice hN (count.le.trans small))
  · apply plainIn
    unfold limit; omega
  · apply plainRead
    · unfold limit; omega

def Basic (z : Method (K hm) j) :=
  (∃ (n : ℕ) (hn : 0 < n) (hr : 0 < j.r)
    (count : p false n = j.p+1) (size : j.b = n*j.r),
    z = Method.first (K hm) hn hr count size) ∨
  (∃ (n : ℕ) (hn : 0 < n) (hr : 0 < j.r)
    (count : p true n = j.p+1) (size : j.c = n*j.r),
    z = Method.last (K hm) hn hr count size) ∨
  (∃ (n : ℕ) (hn : 0 < n) (count : p true n = j.p+1),
    z = Method.held (K hm) hn count)

theorem Basic.heights {z : Method (K hm) j} (h : Basic z)
    (hN : 513 ≤ N) (small : j.p+1 ≤ N^2) (w : ℕ) : Heights (N^29) z w := by
  rcases h with ⟨n,hn,hr,count,size,rfl⟩ | ⟨n,hn,hr,count,size,rfl⟩ | ⟨n,hn,count,rfl⟩
  · exact first hn hr count size w (sizePrice hN (count.le.trans small))
  · exact second hn hr count size w (sizePrice hN (count.le.trans small))
  · exact held hn count w hN small

end
end ThinMatmul.IntegralAlgebra.VectorBranch.Routed
