import PlaceWirePoly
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
open PackedBranch (Job Group Shapes batches)
open PackedFourier (loan)
open Cascade.Compile (Poly)
variable {bs : List (List Job)} {F G : Shapes s}
  {g : Group s (n^50) bs (loan s n) F G}

def totalFee (n I u rows : ℕ) :=
  limit n I u rows (readFee n rows.log2+2) 0

/-- Given the terminal schedule, the whole history expansion can use the
physical reader. The reference uses the original semantic mask, and the
bit charge includes each rank invocation at each prefix. -/
theorem group [DecidableEq (Port n (batches bs))]
    (seen : Occurs g b.path.built.path)
    (hl : batches bs ∈ t.lists) (pos : 0 < SingleRun.issued n I (batches bs))
    (u J U V : ℕ) (a : Fin 3) (f : Fin s → ℕ) :
    let l := batches bs
    let zs := targets n l a J U V f
    let query := fun k : School n u l => (request b R hl a k.2.1.val k.2.2).rank zs
    let fee := rankFee l.length zs.length (readFee n zs.length.log2)
    let p := fun k : School n u l =>
      firstRank (read n l a k.2.1.val k.2.2) zs
    let result := generate bs (lanes n u l) (fun k => (p k).value) fee
    (∀ k, (p k).bits ≤ fee) ∧
    HEq result.value (reference bs (collect (lanes n u l)) query) ∧
    result.bits ≤ totalFee n I u zs.length := by
  dsimp only
  let l := batches bs
  let zs := targets n l a J U V f
  let B := readFee n zs.length.log2
  constructor
  · intro k
    exact (rank_ok b R hl a k.2.1.property k.2.2 J U V f).2
  have eq : (fun k : School n u l => (firstRank (read n l a k.2.1.val k.2.2) zs).value) =
      (fun k => (request b R hl a k.2.1.val k.2.2).rank zs) :=
    funext (fun k => (rank_ok b R hl a k.2.1.property k.2.2 J U V f).1)
  simp only [normalized _ (lanes_nd ..)]
  rw [eq,heq_eq_eq]
  refine ⟨generate_eq _ (lanes_nd ..) _ _,?_⟩
  have jobs := length_bound b hl
  have len := blocks_bound b seen
  have massLe : 1 + mass (batches bs) ≤ n^100 := b.batch_sum hl
  have hi : height (batches bs) ≤ n^100+n^6 := by unfold height;omega
  have fee : lengthFee bs ≤ 12*(n^6+2*n) := by unfold lengthFee;omega
  have k : rankFee (batches bs).length zs.length B + lengthFee bs ≤
      readPrice (n^6) zs.length (B+2) 0 + 12*(n^6+2*n) := by
    unfold rankFee readPrice
    rw [show B+2+6 = B+8 from rfl]
    omega
  exact (generate_bound _ _ _ hi (lanes_room u pos) k).trans
    (Nat.add_le_add (Nat.add_le_add_left fee _) (Nat.mul_le_mul_right _ len))

theorem totalFee_poly {copies u rows : ℕ → ℕ} (hi : Poly copies)
    (hu : Poly u) (hr : Poly rows) :
    Poly (fun i => totalFee i (copies i) (u i) (rows i)) :=
  limit_poly Poly.linear hi hu hr ((readFee_poly (log_poly hr)).add (Poly.constant 2))
    (Poly.constant 0)

end ThinMatmul.ChainRows.Prefix.HistoryCost.WireCost
