import WindowFormat

/-! Deterministic binary export for every retained site. The decoded
tables are exactly the cleared local circuits used by the batched
tensor product, with a uniform degree for the entire branch tree. -/
set_option autoImplicit false
set_option cleanup.letToHave false
set_option maxHeartbeats 890000
set_option exponentiation.threshold 16000
namespace ThinMatmul.IntegralAlgebra.Recover
open PackedBranch (Job Shapes Dots Plan Pooled Pools returned)
open PackedBranch.Parallel (Flow)
open VectorBranch
open LiveCap LiveCap.Inventory
open Bits
attribute [local instance high] wired
variable {m n d s H N P : ℕ} {hm : 0 < m} {jobs : List Job} {F G : Shapes s}
    {V W : Dots} {q : Plan s jobs F G} {z : Adaptive}

def exportBits (hm : 0 < m) (hn : 513 ≤ n) (z : Adaptive)
    (q : Plan s jobs F G) {x : Pools} (pos : 0 < H) (ok : Pooled jobs H V x) :
    Option Word :=
  (generate hm hn z q pos ok).map (file m (n^29)).send

def budget (N : ℕ) :=
  let u := N^1001
  let v := cost (N^2456) (N^29+2)
  let w := u+1+cost u (cost u v)
  cost (N^2068) (cost (2*N) (w+w))

theorem addresses_le (u : Site n d s jobs V)
    (mark : Marked (Adaptive.cfg n z) u.chunk q) (room : 2^(n*d) ≤ N) :
    calls s jobs ≤ N^2068 := by
  have e := u.product mark
  have b := u.scale_bound
  have hp : 0 < d := Nat.pos_of_mul_pos_left (u.hs.trans_le u.narrow)
  have h : n ≤ N :=
    Nat.lt_two_pow_self.le.trans
      ((Nat.pow_le_pow_right (by decide : 0<2) (Nat.le_mul_of_pos_right n hp)).trans room)
  have small := (u.few_plus mark).trans (Nat.pow_le_pow_left h 20)
  have tall : 2^(s*jobs.length) ≤ N^2048 := by
    refine le_trans ?_ (Nat.pow_le_pow_left room _)
    rw [← pow_mul]
    exact Nat.pow_le_pow_right (by decide) (by omega)
  exact (Nat.mul_le_mul small tall).trans_eq (pow_add N 20 2048).symm

theorem file_ok (u : Site n d s jobs V)
    (mark : Marked (Adaptive.cfg n z) u.chunk q) (room : 2^(n*d) ≤ N)
    (hd : n ≤ d) (sm : m ≤ 2^SmoothOrders.commonBits n)
    (f : Flow (K hm) s W q u.kept) (ok : Routed.Ready n f)
    (cap : ∀ j ∈ jobs, Routed.Room n (2^(1001*d)) j) :
    let l := (sequences hm f).map Recipe.emit
    (file m (n^29)).Exact l ∧ ((file m (n^29)).send l).length ≤ budget N := by
  have hn := u.hn
  have size := (count f).trans (addresses_le u mark room)
  have ht {a : ℕ} (h : a ≤ d) : a ≤ N :=
    Nat.lt_two_pow_self.le.trans ((Nat.pow_le_pow_right (by decide : 0<2)
      (h.trans (Nat.le_mul_of_pos_left _ (by omega : 0 < n)))).trans room)
  have pp : 2^(1001*d) ≤ N^1001 := by
    refine le_trans ?_ (Nat.pow_le_pow_left room _)
    rw [← pow_mul,mul_comm 1001]
    exact Nat.pow_le_pow_right (by decide) (Nat.mul_le_mul_right _
      (Nat.le_mul_of_pos_left _ (by omega)))
  have rr : Fourier.rank (SmoothOrders.orders m) ≤ N^2456 := by
    refine (rank_bound hm).trans (sm.trans (le_trans ?_ (Nat.pow_le_pow_left room _)))
    rw [← pow_mul,mul_comm _ 2456,SmoothOrders.commonBits,mul_assoc 2456]
    apply Nat.pow_le_pow_right (by decide)
    exact Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _
      ((BlockVariance.parameters hn).2.1.trans ((BlockVariance.parameters hn).2.2.trans hd)))
  have cc : cellBits m (n^29) ≤ cost (N^2456) (N^29+2) :=
    grow rr (Nat.add_le_add_right (Nat.pow_le_pow_left (ht hd) _) _)
  have pg := Nat.add_le_add (Nat.add_le_add_right pp 1) (grow pp (grow pp cc))
  have last := grow (u.narrow.trans (Nat.mul_le_mul_left 2 (ht le_rfl))) (Nat.add_le_add pg pg)
  let l := (sequences hm f).map Recipe.emit
  have good (t) (ht : t ∈ l) : (entry m (n^29)).Exact t ∧
      ((entry m (n^29)).send t).length ≤ entryBits m (n^29) (2^(1001*d)) s := by
    obtain ⟨r,hr,rfl⟩ := List.mem_map.mp ht
    exact recipe_ok r (recipes_fit f ok cap r hr)
  refine ⟨Codec.exactMany _ (fun a ha => (good a ha).1),?_⟩
  exact (Codec.size _ l _ (fun a ha => (good a ha).2)).2.trans
    (grow ((List.length_map Recipe.emit).le.trans size) last)

theorem export_ok (cross : LiveChart.Front.Crossing) (hm : 0 < m) (u : Site n d s jobs V)
    (mark : Marked (Adaptive.cfg n z) u.chunk q) {x : Pools} (pos : 0 < n^50)
    (ok : Pooled jobs (n^50) V x) (room : 2^(n*d) ≤ N)
    (hd : n ≤ d) (sm : m ≤ 2^SmoothOrders.commonBits n)
    (size : ∀ j ∈ jobs, ClockPlan.Sized (2*2^n) j) :
    ∃ f : Flow (K hm) s (returned jobs (n^50) V) q u.kept,
      Inventory.select hm u.hn z q pos ok = some ⟨u.kept,u.fits,f⟩ ∧
      LiveChart.Realizes n d (Flow.Crop.mk u.kept u.fits f) ∧
      (∀ r ∈ sequences hm f, Recipe.Fits s n (2^(1001*d)) r) ∧
      ∃ w, exportBits hm u.hn z q pos ok = some w ∧ w.length ≤ budget N ∧
        ∀ tail, (file m (n^29)).get (w ++ tail) =
          ((sequences hm f).map Recipe.emit,tail) := by
  obtain ⟨f,hf,h,_⟩ := Inventory.exact_payload cross hm u mark pos ok room
  have hn := u.hn
  have cap : ∀ j ∈ jobs, Routed.Room n (2^(1001*d)) j :=
    fun j hj => Routed.job (by omega) hd le_rfl (size j hj)
  have b := file_ok u mark room hd sm f h.1 cap
  refine ⟨f,hf,h,recipes_fit f h.1 cap,_,?_,b.2,b.1⟩
  rw [exportBits,generate_eq,hf]
  rfl

end ThinMatmul.IntegralAlgebra.Recover
