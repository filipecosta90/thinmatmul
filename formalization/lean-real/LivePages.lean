import LiveReplay
import LiveAddresses

/-! Materialize the actual per-axis address pages on the same plan
that supplies the first and both companion legs. The guard is on the
bit size of the problem, so the exponent below is uniform in n. -/
namespace ThinMatmul.LiveCap.Inventory
open PackedBranch (Job Shapes Dots Plan Layout Pooled Pools returned)
open PackedBranch.Parallel (Flow)
open IntegralAlgebra (K)
open IntegralAlgebra.VectorBranch
open PackedHistory (Rank)
open Adaptive (cfg)
variable {m n d s H N : ℕ} {hm : 0 < m} {jobs : List Job} {F G : Shapes s}
    {V W : Dots} {q : Plan s jobs F G} {z : Adaptive} {j : Job}

abbrev Page := List (List ℕ)
abbrev File := List Page

/-- Preorder injection vectors, first grouped by the three dot axes. -/
def book (f : Flow (K hm) s W q V) : File :=
  List.ofFn (fun i => addresses hm i f)

def generate (hm : 0 < m) (hn : 513 ≤ n) (z : Adaptive)
    (q : Plan s jobs F G) {x : Pools} (pos : 0 < H) (ok : Pooled jobs H V x) : Option File :=
  let r := select hm hn z q pos ok
  let t : Option (Flow.Crop (K hm) s (target jobs H V) q V) := (target_eq jobs H V).symm ▸ r
  t.map fun c => book c.f

theorem generate_eq (hm : 0 < m) (hn : 513 ≤ n) (z : Adaptive)
    (q : Plan s jobs F G) {x : Pools} (pos : 0 < H) (ok : Pooled jobs H V x) :
    generate hm hn z q pos ok = (select hm hn z q pos ok).map (fun c => book c.f) := by
  have aux (A B : Dots) (e : A = B) (r : Option (Flow.Crop (K hm) s A q V)) :
      (e ▸ r : Option (Flow.Crop (K hm) s B q V)).map (fun c => book c.f) =
      r.map (fun c => book c.f) := by cases e; rfl
  exact aux _ _ (target_eq jobs H V).symm _

theorem at_axis (f : Flow (K hm) s W q V) (i : Fin 3) :
    (book f)[i.val]? = some (addresses hm i f) := by
  unfold book
  rw [List.getElem?_eq_getElem (by rw [List.length_ofFn];exact i.isLt),List.getElem_ofFn]

theorem node (i : Fin 3) (a : Layout s j)
    (tail : ∀ h, Plan s jobs (a.next h) G)
    (f : PackedBranch.Parallel.Frame (K hm) j V)
    (g : ∀ h, Flow (K hm) s W (tail h) (f.leave a h)) :
    addresses hm i (Flow.fork (tail:=tail) f g) =
      sendList f.openAt i :: (List.finRange j.batch.M).flatMap (fun h => addresses hm i (g h)) := rfl

structure Bounded (N : ℕ) (t : File) : Prop where
  axes : t.length = 3
  rows : ∀ v ∈ t, FitsTable (N^2068) (N^18944) v
  words : ∀ v ∈ t, v.flatten.length ≤ N^21012

set_option exponentiation.threshold 22000 in
private theorem side_bound (u : Site n d s jobs V)
    (mark : Marked (cfg n z) u.chunk q) (room : 2^(n*d) ≤ N) :
    calls s jobs ≤ N^2068 ∧ ∀ i, entries s jobs (u.kept i) ≤ N^18944 := by
  have e := u.product mark
  have b := u.scale_bound
  have get {j k : ℕ} (small : j ≤ k*(n*d)) : 2^j ≤ N^k := by
    apply le_trans _ (Nat.pow_le_pow_left room k)
    rw [← pow_mul,mul_comm]
    exact Nat.pow_le_pow_right (by decide) small
  have hp : 0 < d := Nat.pos_of_mul_pos_left (u.hs.trans_le u.narrow)
  have h : n ≤ N :=
    (Nat.lt_two_pow_self (n:=n)).le.trans
      (get (k:=1) (by rw [one_mul];exact Nat.le_mul_of_pos_right _ hp) |>.trans_eq (pow_one _))
  constructor
  · have small := (u.few_plus mark).trans (Nat.pow_le_pow_left h 20)
    have tall := get (k:=2048) (j:=s*jobs.length) (by omega)
    exact (Nat.mul_le_mul small tall).trans_eq (pow_add N 20 2048).symm
  intro i
  refine (Nat.mul_le_mul_left _ ((u.fits i).trans (u.incoming_bound i))).trans ?_
  rw [← pow_add]
  exact get (by omega)

set_option exponentiation.threshold 22000 in
theorem bounded_book (u : Site n d s jobs V)
    (mark : Marked (cfg n z) u.chunk q) (room : 2^(n*d) ≤ N)
    (f : Flow (K hm) s W q u.kept) : Bounded N (book f) := by
  obtain ⟨nodes,side⟩ := side_bound u mark room
  have h : ∀ v ∈ book f, FitsTable (N^2068) (N^18944) v := by
    intro v hv
    obtain ⟨i,rfl⟩ := List.mem_ofFn.mp hv
    have t := addressed f i
    exact ⟨t.count.trans nodes,fun w hw => (t.widths _ hw).trans (side i),
      fun w hw a ha => (t.values _ hw a ha).trans_le (side i)⟩
  exact ⟨List.length_ofFn,h,fun v hv => (h v hv).cells.trans_eq (pow_add N 2068 18944).symm⟩

theorem marked_pages (u : Site n d s jobs V) (mark : Marked (cfg n z) u.chunk q)
    (room : 2^(n*d) ≤ N) {rs : List Stamp} {ws : List (List Stamp)} {k : ℕ}
    (hk : windows n u.chunk = k+1) (cuts : sheets n u.chunk = rs::ws)
    (hm : 0 < m) {x : Pools} (pos : 0 < n^50) (ok : Pooled jobs (n^50) V x) :
    ∃ f : Flow (K hm) s (returned jobs (n^50) V) q u.kept,
      Routed.Ready n f ∧ Mapped (cfg n z) rs ws (start u hk) f ∧
      select hm u.hn z q pos ok = some ⟨u.kept,u.fits,f⟩ ∧
      generate hm u.hn z q pos ok = some (book f) ∧ Bounded N (book f) := by
  obtain ⟨f,ready,mapped,pick⟩ := replay hm u mark hk cuts
  exact ⟨f,ready,mapped,pick pos ok,by rw [generate_eq,pick pos ok];rfl,bounded_book u mark room f⟩

end ThinMatmul.LiveCap.Inventory
