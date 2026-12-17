import WindowFileLimit

/-! On every retained page the emitted metadata, all address tables,
all signed edge coordinates, mask endpoints, masks and exact grades
have one lossless representation. We charge for writing the bitstream,
the normalization of empty intervals and the probes for tabulation. -/
set_option autoImplicit false
set_option maxRecDepth 6600
set_option maxHeartbeats 2600000
set_option cleanup.letToHave false
namespace ThinMatmul.BudgetTransfer.Flat
open ShortListScale SmoothOrders Writing Writing.Writer
open Cascade.Compile (Poly)
open IntegralAlgebra.Recover.Bits (Word)
variable {I x y k m n d L t N C D : ℕ} {hn : 513 ≤ n} {j : Fin (n+1)}

def Data.bytes (a : Data I x y k m) (M : ℕ) : Word := (file I x y k m M).emit a

def Data.parse (I x y k m M : ℕ) := (file I x y k m M).take

def clip (b : {v : Data I x y k m // v.Valid n d C}) : {v : Data I x y k m // v.Valid n d C} :=
  ⟨b.val.trim,b.val.valid_trim b.property⟩

def Data.Writable (a : Data I x y k m) (M : ℕ) : Prop :=
  ∀ tail : Word, Data.parse I x y k m M (a.bytes M ++ tail) = some (a,tail)

theorem writable {a : Data I x y k m} {M : ℕ} (r : Ready a M) :
    a.Writable M := (file_ok r).2

theorem written {a : Data I x y k m} {M : ℕ} (r : Ready a M) :
    (a.bytes M).length ≤ Writing.limit M := (file_ok r).1

private def commit {F G : ℕ} (a : {v : Data I x y k m // v.Valid n d C})
    (r : {run : {v : Data I x y k m // v.Valid n d C} × ℕ //
      run.1 = a ∧ run.2 ≤ viewLimit F D G}) (ok : Ready a.val.trim (viewBase F D G)) :
    {run : {v : Data I x y k m // v.Valid n d C} × ℕ //
      run.1 = clip a ∧ run.2 ≤ fullLimit F D G ∧ run.1.val.Writable (viewBase F D G)} := by
  let w := clip r.val.1
  let bytes := w.val.bytes (viewBase F D G)
  have ready : Ready w.val (viewBase F D G) := by unfold w; rw [r.property.1];exact ok
  exact ⟨(w,r.val.2 + 4*w.val.tests.length + bytes.length),congrArg clip r.property.1,
    Nat.add_le_add (Nat.add_le_add r.property.2 (Nat.mul_le_mul_left 4 ready.tests))
      (written ready), writable ready⟩

def normalizedEmit (hl : 184921 ≤ L) (hd : Φ n ≤ d) (hu : d ≤ n^5)
    (g : Marks hn d L j) (i : choices n) (u : Kits hl hd hu g i) :
    {w : (metadata hn d L j).Program i // w.Valid n d (scaleCost L)} :=
  clip (emit hl hd hu g i u)

def Paid.fullReceipt (h : Paid n t L) (hl : 184921 ≤ L)
    (deg : Degree n L (catalogCost L (scaleCost L)) (D*n))
    (j : Aspect n t) (a : PageIndex n N) (i : choices n)
    (u : Kits hl (depthIndex a).property (Nat.le_of_lt_succ (depthIndex a).val.isLt)
      (h.job j.val j.property _ (depthIndex a).property (Nat.le_of_lt_succ (depthIndex a).val.isLt)) i) :
    {run : ({w : (metadata h.large (depth a) L j.val).Program i //
      w.Valid n (depth a) (scaleCost L)}) × ℕ //
      let M := viewBase (scaleCost L) D (8*N)
      run.1 = normalizedEmit hl _ _ _ i u ∧
      run.2 ≤ fullLimit (scaleCost L) D (8*N) ∧ run.1.val.Writable M} :=
  commit (F:=scaleCost L) (G:=8*N) (D:=D) (emit hl _ _ _ i u)
    (h.receipt hl deg j a i u) (h.storage hl deg j a i u)

def Paid.fullBuild (h : Paid n t L) (hl : 184921 ≤ L) (N : ℕ)
    (build : ∀ (j : Aspect n t) (a : PageIndex n N) (i : choices n),
      let hd : Φ n ≤ depth a := (depthIndex a).property
      let hu : depth a ≤ n^5 := Nat.le_of_lt_succ (depthIndex a).val.isLt
      Kits hl hd hu (h.job j.val j.property _ hd hu) i) :
    Input n t L N where
  ready := h.ready hl
  large := hl
  get j a i := normalizedEmit hl (depthIndex a).property (Nat.le_of_lt_succ (depthIndex a).val.isLt)
    (h.job j.val j.property _ (depthIndex a).property (Nat.le_of_lt_succ (depthIndex a).val.isLt))
    i (build j a i)

end ThinMatmul.BudgetTransfer.Flat
