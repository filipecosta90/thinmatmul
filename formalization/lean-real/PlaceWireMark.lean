import PlaceWireEquality

/-! The same mixed-radix reader supplies the history, the carried
address and the exact test for all three legs. The arity is computed
by the bounded scan even when used as the wire loop count. We include
a surcharge for following all links of both returned row closures on
every requested coordinate. -/
set_option autoImplicit false
set_option maxHeartbeats 1250000
set_option maxRecDepth 5600
namespace ThinMatmul.ChainRows.Prefix.HistoryCost.WireCost
open IntegralAlgebra
open PackedHistory (Batch History)
open PackedRestriction (Slot Wire Dot Tag tags)
open MultiState (Coord schedule)
open SingleRun (Three radix)
open ColumnX (grid)
open BudgetTransfer (Packed)
open SmoothOrders (Reserved needed lengthAt)
open ThinMatmul.ChainRows.Prefix.HistoryCost.Mask (inputWidth)
variable {n H L μ d p m I U V s : ℕ} {plain : Bool} {t : Three n d μ}
  (b : Packed L t plain) {w : needed n t.lists → ℕ}
  (R : Reserved n H (lengthAt n t.lists) p m w)
  {l : List Batch} (hl : l ∈ t.lists)

def repeatFee (S : ℕ) := (S+3*S)*(2*(2+S*(S+S+8)^2))

def fields (n : ℕ) (l : List Batch) :=
  (l.map fun t => PackedHistory.width (radix n) t).sum

theorem fields_le (n : ℕ) (l : List Batch) : fields n l ≤ mass l := by
  induction l with
  | nil => exact le_rfl
  | cons b l ih =>
    exact Nat.add_le_add (PackedHistory.width_spec (SingleRun.radix_size n).1 b).1 ih

/-- One slot field per history digit, plus the three wire scans. -/
theorem reads_le {S : ℕ} (n : ℕ) (l : List Batch) (sm : mass l ≤ S) :
    let d := arity n l
    (fields n l+3*d)*(2*(2+d*(d+d+8)^2)) ≤ repeatFee S := by
  have u := (fields_le n l).trans sm
  have v : arity n l ≤ S := (columns_le n l).trans sm
  dsimp only [repeatFee]
  gcongr

def execute (n : ℕ) (l : List Batch) (a : Fin 3)
    (x : History l) (q : Dot) (j : Tag l) (z : Port n l)
    (D : ℕ) (e : D = arity n l) : Invoice Bool :=
  run n (n^6) (n^100) x a q j (show Wire (grid n l) D from e.symm ▸ z)

theorem execute_eq (n : ℕ) (l : List Batch) (a : Fin 3)
    (x : History l) (q : Dot) (j : Tag l) (z : Port n l)
    (D : ℕ) (e : D = arity n l) :
    execute n l a x q j z D e = run n (n^6) (n^100) x a q j z := by
  subst D
  rfl

abbrev Reading (l : List Batch) (I U V s : ℕ) := History l × Coord I U V s × Bool

def read (n : ℕ) (l : List Batch) (a : Fin 3) (j : Tag l) (z : Port n l)
    (u : Terminal n l a I U V s) : Invoice (Reading l I U V s) :=
  let v := lookup n l a u
  let clock := span (radix n) l
  let h := execute n l a v.value.1 v.value.2.2 j z clock.value (span_eq ..)
  ⟨(v.value.1,v.value.2.1,h.value),v.bits+clock.bits+h.bits+repeatFee (n^100)+16⟩

def readFee (n X : ℕ) :=
  lookupFee n (n^6) (n^100) X + clockFee (inputWidth n (n^6)) (n^6) (n^100) +
    cost n (n^6) (n^100) + repeatFee (n^100)+16

def request [DecidableEq (Port n l)] (a : Fin 3) (j : Tag l) (z : Port n l) :
    Query (Coord I U V s) (Terminal n l a I U V s) l :=
  ⟨fun u => (unpack n l a u).1, fun u => (unpack n l a u).2.1,
   fun u => Recover.detect R.1 (radix n) a (port b R hl a)
      (unpack n l a u).1 (unpack n l a u).2.2 j z⟩

variable [DecidableEq (Port n l)]

theorem read_ok (a : Fin 3) {j : Tag l} (hj : j ∈ tags (radix n) l) (z : Port n l)
    (u : Terminal n l a I U V s) :
    let q := request (I:=I) (U:=U) (V:=V) (s:=s) b R hl a j z
    (read n l a j z u).value = (q.hist u,q.addr u,q.test u) := by
  simp only [read,execute_eq,lookup_eq,request]
  exact congrArg (fun k => ((unpack n l a u).1,(unpack n l a u).2.1,k))
    (actual b R hl a (unpack n l a u).1 (returned u) hj z).1

include b R hl in
theorem read_le (a : Fin 3) {j : Tag l} (hj : j ∈ tags (radix n) l) (z : Port n l)
    (u : Terminal n l a I U V s) {f : Fin s → ℕ} (hu : u ∈ schedule _ _ _ f)
    :
    (read n l a j z u).bits ≤ readFee n (schedule (I*(PackedHistory.all l).length)
      (U*(PackedRestriction.box (SingleRun.right n l (a+2)) (arity n l)).length)
      (V*(PackedRestriction.box (SingleRun.right n l (a+1)) (arity n l)).length) f).length.log2 := by
  have h := length_bound b hl
  have bnd : mass l ≤ n^100 := (Nat.le_add_left ..).trans (b.batch_sum hl)
  have eq := (actual b R hl a (unpack n l a u).1 (returned u) hj z).2
  have lm := lookup_fee u h bnd (small_of_mem hu)
  simp only [read,execute_eq,lookup_eq]
  exact Nat.add_le_add_right (Nat.add_le_add_right
    (Nat.add_le_add (Nat.add_le_add lm (span_cost n l h bnd)) eq) _) _

end ThinMatmul.ChainRows.Prefix.HistoryCost.WireCost
