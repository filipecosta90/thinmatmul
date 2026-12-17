import ResidueLog

/-! Local files along the adaptive path, including all three runs. -/
set_option autoImplicit false
set_option maxHeartbeats 1500000
set_option maxRecDepth 6500
namespace ThinMatmul.IntegralAlgebra.Recover.Radix
open PackedBranch (Job Shapes Dots Group Plan Pooled Pools)
open PackedFourier (loan)
open ChainRows (Occurs)
open LiveCap Bits
open BudgetTransfer (Packed)
open SmoothOrders (commonBits)
variable {m n d s k N L : ℕ} {hm : 0 < m} {jobs : List Job} {F G : Shapes s}
    {V W : Dots} {q : Plan s jobs F G} {z : Adaptive} {x : Pools} {A B : Shapes s}
    {bs before after : List (List Job)} {v : Option (Word × ℕ)}
    {hn : 513 ≤ n} {plain : Bool} {ok : Pooled jobs (n^50) V x}
    {g : Group s (n^50) bs (loan s n) A B}
    (hm : 0 < m) (b : Packed L (Adaptive.traces hn d z) plain)
    (good : Timed z b.path.built.path) (sm : m ≤ 2^commonBits n) (room : 2^(n*d) ≤ N)

include good sm room in
theorem issued (seen : Occurs g b.path.built.path) (mem : AtBlock q ok g before after) :
    ∃ w fee, emitOne hm hn z N q ok = some (w,fee) ∧ fee ≤ readerLimit N ∧
      exportBits hm hn z q (Nat.pow_pos (by omega)) ok = some w ∧
      ∀ tail, generate hm hn z q (Nat.pow_pos (by omega)) ok =
        some ((file m (n^29)).get (w++tail)).1 ∧ ((file m (n^29)).get (w++tail)).2 = tail := by
  obtain ⟨u,_,_,mark⟩ := timed_site b good seen mem
  have nd : n ≤ d := (Nat.le_mul_of_pos_right _ (Population.mesh_size
    (show 257 ≤ n by omega)).1).trans
    ((Nat.le_mul_of_pos_right _ (Population.ell_pos _)).trans b.path.built.hd)
  have j : jobs ∈ bs := by rw [mem.cut.1];simp
  have pos : 0 < n^50 := Nat.pow_pos (by omega)
  obtain ⟨w,f,eq,e,v⟩ := write_exact hm u mark pos ok room nd sm
    (fun i h => (b.path.sizes _ seen.mem jobs j i h).1)
  have a := Inventory.Meter.choose_paid hm u mark ok room
  refine ⟨w,_,?_,Nat.add_le_add a.2 e,v⟩
  unfold emitOne
  rw [eq]
  rfl

include good sm room in
theorem fee_ok (hit : v ∈ emitPath hm hn z N b.path.built.path) :
    ∃ w fee, v = some (w,fee) ∧ fee ≤ readerLimit N := by
  obtain ⟨_,_,_,_,g,seen,here⟩ := (path_iff hm hn z N _).mp hit
  obtain ⟨_,_,_,_,_,q,ok,_,_,mem,rfl⟩ := (group_iff hm hn z N g).mp here
  obtain ⟨w,fee,eq,h,_⟩ := issued hm b good sm room seen mem
  exact ⟨w,fee,eq,h⟩

end ThinMatmul.IntegralAlgebra.Recover.Radix
