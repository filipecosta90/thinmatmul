import PlaceWireBudget

/-! The exact outer input selections. For each prescribed passive
lane and selected history this pass produces the optional terminal
row used by RunsParallel.feed. It performs the test, rank and
residual-coordinate checks anew at every visited row. -/
set_option autoImplicit false
set_option maxHeartbeats 1200000
set_option maxRecDepth 5200
namespace ThinMatmul.ChainRows.Prefix.HistoryCost.WireCost
open IntegralAlgebra
open IntegralAlgebra.VectorBranch (On)
open PackedHistory (Batch History)
open PackedRestriction (Tag tags)
open MultiState (Coord schedule)
open SingleRun (Three radix)
open BudgetTransfer (Packed)
open SmoothOrders (Reserved needed lengthAt)
variable {n H L μ d p m I J U V s u : ℕ} {plain : Bool} {t : Three n d μ}
  (b : Packed L t plain) {w : needed n t.lists → ℕ}
  (R : Reserved n H (lengthAt n t.lists) p m w)
  {l : List Batch} (hl : l ∈ t.lists)

def totals {A B : Type} (g : A → Invoice B) : List A → Invoice (List B)
  | [] => ⟨[],0⟩
  | x::xs =>
      let h := g x
      let q := totals g xs
      ⟨h.value::q.value,h.bits + q.bits⟩

theorem totals_ok {A B : Type} {k : ℕ} (f : A → B) (g : A → Invoice B)
    (h : ∀ x, (g x).value = f x ∧ (g x).bits ≤ k) (xs : List A) :
    (totals g xs).value = xs.map f ∧ (totals g xs).bits ≤ xs.length*k := by
  induction xs with
  | nil => exact ⟨rfl,Nat.zero_le _⟩
  | cons a xs ih =>
    rw [totals,List.length_cons,Nat.succ_mul xs.length,Nat.add_comm (xs.length*k)]
    exact ⟨congrArg₂ List.cons (h a).1 ih.1,Nat.add_le_add (h a).2 ih.2⟩

def selector (a : Fin 3) (J U V : ℕ) (f : Fin s → ℕ) (k : School n u l) :=
  firstRank (read n l a k.2.1.val k.2.2) (targets n l a J U V f)

def active (a : Fin 3) (J U V : ℕ) (f : Fin s → ℕ) (k : School n u l) :=
  (selector a J U V f k).value

def orders (n u : ℕ) (l : List Batch) (a : Fin 3) (J U V : ℕ) (f : Fin s → ℕ) :=
  (more (active a J U V f) (lanes n u l)).pair (keys (schedule J U V f))

abbrev Need (n u : ℕ) (l : List Batch) (a : Fin 3) (J U V : ℕ) (f : Fin s → ℕ) :=
  More (active (n:=n) (u:=u) (l:=l) a J U V f) × On (schedule J U V f)

def choose (a : Fin 3) (f : Fin s → ℕ) (k : Need n u l a J U V f) :=
  findSource (read n l a k.1.1.2.1.val k.1.1.2.2) k.1.2.val k.2.val (targets n l a J U V f)

variable [DecidableEq (Port n l)] [DecidableEq (Coord J U V s)]

def desired (a : Fin 3) (f : Fin s → ℕ) (k : Need n u l a J U V f) :=
  let q := request (I:=J) (U:=U) (V:=V) (s:=s) b R hl a k.1.1.2.1.val k.1.1.2.2
  let z := targets n l a J U V f
  have h : active a J U V f k.1.1 = q.rank z :=
    (rank_ok b R hl a k.1.1.2.1.property k.1.1.2.2 J U V f).1
  q.query z ⟨k.1.2.val,h ▸ k.1.2.property⟩ k.2

theorem selections (pos : 0 < SingleRun.issued n I l)
    (u : ℕ) (a : Fin 3) (f : Fin s → ℕ) :
    let c := orders n u l a J U V f
    let q := totals (choose a f) c.entries
    let ys := schedule J U V f
    let zs := targets n l a J U V f
    q.value = c.entries.map (desired b R hl a f) ∧
    q.bits ≤ (u*I*I*ys.length) * findFee l.length (height l) s ys.length.log2
      (readFee n zs.length.log2) zs.length := by
  let c := orders n u l a J U V f
  let ys := schedule J U V f
  let zs := targets n l a J U V f
  let fee := findFee l.length (height l) s ys.length.log2
    (readFee n zs.length.log2) zs.length
  have one (k : Need n u l a J U V f) :
      (choose a f k).value = desired b R hl a f k ∧ (choose a f k).bits ≤ fee := by
    have e := (rank_ok b R hl a k.1.1.2.1.property k.1.1.2.2 J U V f).1
    have h := k.1.2.property
    change IntegralAlgebra.VectorBranch.Fixed 0
      (firstRank (read n l a k.1.1.2.1.val k.1.1.2.2) zs).value k.1.2.val at h
    rw [e] at h
    exact source_ok b R hl a k.1.1.2.1.property k.1.1.2.2 f ⟨k.1.2.val,h⟩ k.2
  have le : c.size ≤ u*I*I*ys.length := by
    simp only [c,orders,Schedule.size_pair]
    have e : (keys ys).size = ys.length := List.length_attach ..
    exact Nat.mul_le_mul ((more_size _ _).trans (lanes_room u pos)) e.le
  have p := totals_ok _ _ one c.entries
  exact ⟨p.1,p.2.trans (Nat.mul_le_mul_right _ le)⟩

end ThinMatmul.ChainRows.Prefix.HistoryCost.WireCost
