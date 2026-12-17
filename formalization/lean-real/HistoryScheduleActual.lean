import HistoryScheduleChain
import ChainBlockBill
import TraceBudget
/-!
Application to the exact prefix schedules in `RunsParallel.masked`.
Their rank and wire factors are both bounded by the input copy count.
The remaining arguments are the number of simultaneous instances,
the terminal row list length and the price of the external mask and
address routines. The history search costs below include every visit.
-/
set_option maxHeartbeats 900000
namespace ThinMatmul.ChainRows.Prefix.HistoryCost
open IntegralAlgebra
open PackedHistory (History Batch)
open PackedBranch (batches Job Group Shapes)
open SingleRun (ranks Three radix columns)
open PackedRestriction (tags tags_nd Wire wires wires_nd)
open PackedReserve (wires_all)
open ColumnX (grid)
open PackedFourier (loan)
open BudgetTransfer (Packed)
open Population (ell r)
variable {n t μ d I L : ℕ} {plain : Bool} {a : Three n d μ}
  {U W : Shapes t} {l : List Batch} {bs : List (List Job)}
  {g : Group t (n^50) bs (loan t n) U W} {Y Z : Type}

def scan (f : Z → Bool) (fee : ℕ) : List Z → Invoice (Option Z)
  | [] => ⟨none,2⟩
  | z::zs =>
    if f z then ⟨some z,fee+6⟩
    else let r := scan f fee zs; ⟨r.value,r.bits+fee+6⟩

theorem scan_ok (f : Z → Bool) (fee : ℕ) (zs : List Z) :
    (scan f fee zs).value = zs.find? f ∧
    (scan f fee zs).bits ≤ 2 + zs.length*(fee+6) := by
  induction zs with
  | nil => exact ⟨rfl,by simp [scan]⟩
  | cons z zs ih =>
    cases e : f z <;> simp [scan,e,List.find?,Nat.succ_mul,ih.1] <;> omega

def readRank (q : Query Y Z l) (zs : List Z) (testFee historyFee : ℕ) : Invoice (History l) :=
  let v := scan q.test testFee zs
  ⟨(v.value.map q.hist).getD (seed l),v.bits+historyFee+4*l.length+12⟩

theorem readRank_eq (q : Query Y Z l) (zs : List Z) (f h : ℕ) :
    (readRank q zs f h).value = q.rank zs := by
  simp only [readRank,(scan_ok ..).1,Query.rank]

def readPrice (len rows f h : ℕ) := 14 + rows*(f+6) + h + 4*len

theorem readRank_cost (q : Query Y Z l) (zs : List Z) (f h : ℕ) :
    (readRank q zs f h).bits ≤ readPrice l.length zs.length f h := by
  have := (scan_ok q.test f zs).2
  simp only [readRank,readPrice]
  omega

abbrev School (n u : ℕ) (l : List Batch) :=
  Lane u (radix n) l (grid n l) (columns (radix n) l)

def lanes (n u : ℕ) (l : List Batch) : Schedule (School n u l) :=
  (Schedule.fin u).pair ((keys (tags (radix n) l)).pair
    ⟨wires (grid n l) (columns (radix n) l), wires_all _ _⟩)

theorem lanes_nd (n u : ℕ) (l : List Batch) : (lanes n u l).entries.Nodup :=
  PackedDigit.cross_nodup (List.nodup_finRange _)
    (PackedDigit.cross_nodup (tags_nd _ _).attach (wires_nd ..))

theorem lanes_size (n u : ℕ) (l : List Batch) :
    (lanes n u l).size = u * SingleRun.price n l := by
  rw [lanes,Schedule.size_pair,Schedule.size_fin,Schedule.size_pair]
  change u * ((tags (radix n) l).attach.length * (wires _ _).length) = _
  rw [List.length_attach,PackedRestriction.tags_length,PackedRestriction.wire_count]
  rfl

theorem rank_budget (h : 0 < SingleRun.issued n I l) :
    SingleRun.price n l ≤ I ∧ ranks l ≤ I := by
  have h' := Nat.pos_of_mul_pos_left (show 0 < ranks l * (I / SingleRun.price n l) from h)
  have hp : SingleRun.price n l ≤ I := Nat.le_of_not_gt (by
    intro e
    rw [Nat.div_eq_of_lt e] at h'
    omega)
  exact ⟨hp,(SingleRun.ranks_le_price ..).trans hp⟩

theorem lanes_room (u : ℕ) (h : 0 < SingleRun.issued n I l) :
    (lanes n u l).size * ranks l ≤ u*I*I := by
  rw [lanes_size]
  exact Nat.mul_le_mul (Nat.mul_le_mul_left _ (rank_budget h).1) (rank_budget h).2

theorem length_bound (b : Packed L a plain) (hl : l ∈ a.lists) :
    l.length ≤ n^6 := by
  have P := b.path.built
  have hn := P.hn
  have le : l.length ≤ SingleRun.moves a.lists := by
    unfold SingleRun.moves
    rw [List.length_flatten]
    exact List.single_le_sum (fun _ _ => Nat.zero_le _) _ (List.mem_map_of_mem hl)
  have cost := (SingleRun.three_counts a (show 257 ≤ n by omega) P.hm P.hd P.hu).2.1
  refine le.trans ((Nat.le_mul_of_pos_right _ (Population.ell_pos n)).trans
    (cost.trans ?_))
  rw [show n^6 = n*n^5 by ring]
  exact Nat.mul_le_mul (by omega) P.hu

theorem blocks_bound (b : Packed L a plain) (seen : Occurs g b.path.built.path) :
    bs.length ≤ 2*n := by
  have hn := b.path.built.hn
  have len : bs.length * ell n ≤ 2*r n := b.path.matchJobs.short seen.mem
  exact ((Nat.le_mul_of_pos_right _ (Population.ell_pos n)).trans len).trans
    (Nat.mul_le_mul_left _ (Population.mesh_size (show 257 ≤ n by omega)).2.1)

def limit (n I u rows f h : ℕ) :=
  let fee := 12*(n^6+2*n)
  let k := readPrice (n^6) rows f h + fee
  2 + fee + 2*n * (2 + u*I*I * rate (n^100+n^6) k)

/-- The branch may evaluate the initial lookup independently for
each scheduled prefix. The suffix portions of all previous cuts are
charged on every such evaluation. -/
theorem actual (b : Packed L a plain) (seen : Occurs g b.path.built.path)
    (hl : batches bs ∈ a.lists) (pos : 0 < SingleRun.issued n I (batches bs))
    (u : ℕ) (q : School n u (batches bs) → Query Y Z (batches bs))
    (zs : List Z) (f h : ℕ) :
    let p := fun i => (q i).rank zs
    let t := generate bs (lanes n u (batches bs))
      (fun i => (readRank (q i) zs f h).value)
      (readPrice (batches bs).length zs.length f h)
    HEq t.value (reference bs (collect (lanes n u (batches bs))) p) ∧
    t.bits ≤ limit n I u zs.length f h := by
  simp only [normalized _ (lanes_nd ..)]
  have hh : (fun i => (readRank (q i) zs f h).value) = (fun i => (q i).rank zs) := funext (fun _ => readRank_eq ..)
  rw [hh,heq_eq_eq]
  refine ⟨generate_eq _ (lanes_nd ..) _ _,?_⟩
  have jobs := length_bound b hl
  have len := blocks_bound b seen
  have massLe : 1 + mass (batches bs) ≤ n^100 := b.batch_sum hl
  have hi : height (batches bs) ≤ n^100+n^6 := by unfold height;omega
  have fee : lengthFee bs ≤ 12*(n^6+2*n) := by unfold lengthFee;omega
  have k : readPrice (batches bs).length zs.length f h + lengthFee bs ≤
      readPrice (n^6) zs.length f h + 12*(n^6+2*n) := by unfold readPrice;omega
  exact (generate_bound _ _ _ hi (lanes_room u pos) k).trans
    (Nat.add_le_add (Nat.add_le_add_left fee _) (Nat.mul_le_mul_right _ len))

open Cascade.Compile Poly in
theorem limit_poly {n I u rows f h : ℕ → ℕ} (pn : Poly n) (pi : Poly I)
    (pu : Poly u) (pr : Poly rows) (pf : Poly f) (ph : Poly h) :
    Poly (fun N => limit (n N) (I N) (u N) (rows N) (f N) (h N)) := by
  have fee := (constant 12).mul ((pn.power 6).add ((constant 2).mul pn))
  have k := ((((constant 14).add (pr.mul (pf.add (constant 6)))).add ph).add
    ((constant 4).mul (pn.power 6))).add fee
  have ht := (pn.power 100).add (pn.power 6)
  have rt := ((((constant 44).mul ht).mul ((((constant 2).mul ht).add
    (constant 1)).power 2)).add k).add (constant 32)
  exact ((constant 2).add fee).add (((constant 2).mul pn).mul
    ((constant 2).add (((pu.mul pi).mul pi).mul rt)))

end ThinMatmul.ChainRows.Prefix.HistoryCost
