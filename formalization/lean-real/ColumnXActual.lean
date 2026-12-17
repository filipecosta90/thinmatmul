import ColumnXGrid
import OrderVolume

/-! Instantiate the three column families with precisely the orders on
the current ticket. Charge a prime-power digit for every occurrence. -/
namespace ThinMatmul.IntegralAlgebra.ColumnX
open Initial (radius reserve width)
open SpareCopies
open Population (ell)
open SingleRun.Spare (reserved)
open IntegralLayers (exponent raw)
open WindowPower (budget)
open PackedFourier.X (join join_onto)
noncomputable section
attribute [local instance] Lean.Grind.Semiring.natCast
variable {m n D N b k : ℕ} {hm : 0 < m} {B S T : Type}

open PackedRestriction (Wire Dimensions wires wires_nd positions)
open PackedReserve (Within embed embed_inj wires_all)
open BodyColumns (Ready Grid hit)
open BodyColumns.Ready (Room valid)
open PackedFourier (Table)
open Classical
variable {P A L R : Dimensions} {d C c : ℕ} {q : Table (K hm) P d}

open SmoothOrders (Reserved needed lengthAt commonBits paddedAt)
open SingleRun (Three columns radix calls)
open PackedHistory (Batch)
open PackedBranch (Shapes)
open PackedFourier (Ticket)
variable {M H p : ℕ} {a : Three n D M} {ts : List Ticket}
  {F G : Shapes (2*D)} {w : needed n a.lists → ℕ}
  (b₀ : Prepared n D M a ts F G)
  (res : Reserved n H (lengthAt n a.lists) p m w)
  {l : List Batch} (hl : l ∈ a.lists)

def count (n : ℕ) (f : ℕ → ℕ) (l : List Batch) :=
  ((calls n l).map (SmoothOrders.charge f)).sum

abbrev grid (n : ℕ) (l : List Batch) := PackedReserve.reserve n (SingleRun.out n l)

theorem counts :
    factors (padded_group res l hl).P (columns (radix n) l) = count n (paddedAt w) l := by
  simp [factors,charge,count,calls,SingleRun.orders,padded_group,
    Function.comp_def,SmoothOrders.charge]

theorem supply : Supply res.1 n (padded_group res l hl).P (columns (radix n) l)
    (padded_group res l hl).q where
  divides i j h := by
    apply (cap_order res (t:=SingleRun.out n l i j) _).2.2
    by_cases trivial : SingleRun.out n l i j = 1
    · exact .inr trivial
    · exact .inl (by simp [needed,trivial,call_length hl i h])
  sizes := Initial.part_size res
  root i j h _ := by simp only [padded_group,table,dite_eq_left h]

include b₀ in
theorem positive : 0 < D :=
  (Nat.mul_pos (Nat.mul_pos (Nat.lt_of_lt_of_le (by decide) b₀.hn)
    (Population.mesh_size (le_trans (by decide) b₀.hn)).1)
      (Population.ell_pos n)).trans_le b₀.hd

include b₀ in
theorem narrow : SingleRun.integers n a.lists ≤ 27*D :=
  (Nat.le_mul_of_pos_right _ (Population.ell_pos n)).trans
    (SingleRun.three_counts a (le_trans (by decide) b₀.hn) b₀.hm b₀.hd b₀.hu).1

theorem one_group {ls : SingleRun.Lists} (h : l ∈ ls) :
    3*columns (radix n) l ≤ SingleRun.integers n ls := by
  exact List.single_le_sum (fun _ _ => Nat.zero_le _) _
    (List.mem_map_of_mem (f:=fun u => 3*columns (radix n) u) h)

include b₀ hl in
theorem bits : commonBits n * columns (radix n) l ≤ n^29 := by
  have h : columns (radix n) l ≤ n^6 := by
    have le := (one_group (n:=n) hl).trans (narrow b₀)
    have h₁ := Nat.mul_le_mul (show 27 ≤ n by have := b₀.hn; omega) b₀.hu
    rw [← pow_succ'] at h₁
    change 27 * D ≤ n^6 at h₁
    omega
  refine (Nat.mul_le_mul (Initial.common_bits b₀.hn) h).trans ?_
  rw [← pow_add]
  exact Nat.pow_le_pow_right (by have := b₀.hn; omega) (by decide)

theorem actual (small : m ≤ 2^commonBits n)
    (e : B ≃ Fin b) (src dst : GridAddr B n D (grid n l) (columns (radix n) l) ↪ Fin N)
    (enough : b*padded n D*(wires (grid n l) (columns (radix n) l)).length ≤ N) :
    ∃ (t : ℕ) (g : Program res.1 n D N),
      Cost g (columns (radix n) l) (count n (paddedAt w) l) t ∧
      Computes (BodyColumns.actual b₀ res hl small) (BodyColumns.room res hl)
        (padded_group res l hl).cap g src dst := by
  rw [← counts res hl]
  exact build (supply res hl) _ _ _ b₀.hn b₀.hu small (positive b₀) (bits b₀ hl) e src dst enough



open PackedBranch (Group Job Dots config batches times volume finalDots allocate)
open PackedRestriction (Wide sizes Tag tags plus box)
open PackedFourier (auxOn)
open PackedHistory (all)
open MultiState (schedule Shape)
open Body (staged wiresOf)
open ScanCircuit (sumOn)

/-- Compose the load, three families of transforms and normalization
on a visible output wire of an actual packed group. -/
theorem Computes.runX {s I B₀ : ℕ} {bs : List (List Job)} {V : Dots} {U W : Shapes s}
    {r : Ready hm C c P d q} {room : Room (sizes B₀ (batches bs)) L P d}
    {cap : Within d P R} {f : Program hm n D N}
    {src dst : GridAddr B n D R d ↪ Fin N}
    (comp : Computes r room cap f src dst)
    (g : Group s H bs V U W) (pos : 0 < H) (hb : 4 ≤ B₀)
    (enough : Wide B₀ (batches bs) d) (small : ∀ b ∈ batches bs, b.s ≤ B₀)
    (reader : Group.Reader (K hm))
    (x : (config (I/(wiresOf B₀ (batches bs) R d).length) V U).X)
    (hx : x ∈ schedule _ _ _ (Shape.x ∘ U))
    (j : Tag (batches bs)) (hj : j ∈ tags B₀ (batches bs)) (t : Wire P d)
    (data : (config (I/(wiresOf B₀ (batches bs) R d).length*(all (batches bs)).length)
      (times (finalDots H bs V) (PackedBranch.volume d L)) W).X → K hm)
    (v : Fin N → K hm) (a : B) (i : Fin (reserved n D)) :
    let I' := I/(wiresOf B₀ (batches bs) R d).length
    let cs := ((config (I'*(all (batches bs)).length)
      (times (finalDots H bs V) (PackedBranch.volume d L)) W).tensor (K hm)).xs
    let h := g.byRank I pos hb enough small (auxOn B₀ (batches bs) L q room.2 cap) reader
    let p := allocate I (wiresOf B₀ (batches bs) R d) (x,j,embed cap t)
    let input := staged B₀ 0 j cs (PackedBranch.unpack (batches bs) (box (L 2) d) (box (L 1) d))
      (fun h c => ((g.read (K hm) reader I' pos).run h).maps.left c x) data
    (∀ z, v (src (a,i,z)) = (r.left room cap).load input z) →
      Layer.run (raw f.fs) v (dst (a,i,embed cap t)) =
        sumOn cs (fun c => h.maps.left c p * data c) := by
  intro I' cs h p input load
  exact (comp v a i input load _).trans
    (BodyColumns.runX (I:=I) g pos hb enough small reader q room.2 cap
      (r.left room cap) x hx j hj t data)

end
end ThinMatmul.IntegralAlgebra.ColumnX
