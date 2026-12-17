import PlaceWireTags

/-! Produce the exact tag/point lane list and recover its radix.
All finite point axes use the computed order, not an oracle or the
binomial implementation occurring in a type. -/
set_option autoImplicit false
set_option maxHeartbeats 1350000
set_option maxRecDepth 5200
namespace ThinMatmul.ChainRows.Prefix.HistoryCost.WireCost
open IntegralAlgebra.ColumnX (grid)
open PackedHistory (Batch History)
open PackedRestriction (Tag tags wires points Wire)
open PackedDigit (cross cross_length)
open SingleRun (radix price)
open ThinMatmul.ChainRows.Prefix.HistoryCost.Mask (inputWidth)
variable {n W I u d : ℕ} {l : List Batch}

def axesList (n : ℕ) (l : List Batch) (a : Fin 3) (d : ℕ) :=
  grow (orderAt n (seed l) a) (orderAt_ok n (seed l) a) d

theorem axesList_eq (n : ℕ) (l : List Batch) (a : Fin 3) (d : ℕ) :
    (axesList n l a d).value = points (grid n l a) d := grow_ok ..

def axesPrice (n W : ℕ) := 4 + n^100*(orderPrice n+expandMax W)

theorem axesList_le (a : Fin 3) (hl : l.length ≤ n^6) (hs : mass l ≤ n^100)
    (hd : d ≤ n^100) (p : 0 < (points (grid n l a) d).length)
    (h : (points (grid n l a) d).length ≤ W) :
    (axesList n l a d).bits ≤ axesPrice n W :=
  (grow_cost _ (orderAt_ok n (seed l) a) (fun i => orderAt_le _ _ i hl hs) p h).trans
    (Nat.add_le_add_left (Nat.mul_le_mul_right _ hd) 4)

def wireList (n : ℕ) (l : List Batch) (d : ℕ) : Invoice (List (Wire (grid n l) d)) :=
  let a := axesList n l 0 d
  let b := axesList n l 1 d
  let c := axesList n l 2 d
  let y := cross b.value c.value
  ⟨cross a.value y, a.bits+b.bits+c.bits+expandFee b.value.length c.value.length+
    expandFee a.value.length y.length⟩

theorem wireList_eq (n : ℕ) (l : List Batch) (d : ℕ) :
    (wireList n l d).value = wires (grid n l) d := by
  simp only [wireList,axesList_eq,wires]

def wireRowsPrice (n W : ℕ) := 3*axesPrice n W + 2*expandMax W

theorem split_le {a b : ℕ} (p : 0 < a*b) (h : a*b ≤ W) :
    (0 < a ∧ a ≤ W) ∧ (0 < b ∧ b ≤ W) :=
  ⟨⟨Nat.pos_of_mul_pos_right p,(Nat.le_mul_of_pos_right _ (Nat.pos_of_mul_pos_left p)).trans h⟩,
   ⟨Nat.pos_of_mul_pos_left p,(Nat.le_mul_of_pos_left _ (Nat.pos_of_mul_pos_right p)).trans h⟩⟩

theorem wireList_le (hl : l.length ≤ n^6) (hs : mass l ≤ n^100)
    (hd : d ≤ n^100) (p : 0 < (wires (grid n l) d).length)
    (h : (wires (grid n l) d).length ≤ W) :
    (wireList n l d).bits ≤ wireRowsPrice n W := by
  simp only [wires,cross_length] at p h
  obtain ⟨⟨pa,ha⟩,⟨py,hy⟩⟩ := split_le p h
  obtain ⟨⟨pb,hb⟩,⟨pc,hc⟩⟩ := split_le py hy
  have e := Nat.add_le_add (Nat.add_le_add (Nat.add_le_add
    (Nat.add_le_add (axesList_le 0 hl hs hd pa ha) (axesList_le 1 hl hs hd pb hb))
    (axesList_le 2 hl hs hd pc hc)) (expand_le py hy)) (expand_le p h)
  simp only [wireList,axesList_eq,cross_length]
  exact e.trans_eq (by unfold wireRowsPrice;omega)

def useTags {A : Type} (x : Invoice (List A)) (t : List A) (e : x.value = t) :
    List {a // a ∈ t} :=
  e ▸ x.value.attach

theorem useTags_eq {A : Type} (x : Invoice (List A)) (t : List A) (e : x.value = t) :
    useTags x t e = t.attach := by subst t;rfl

def wheel (n : ℕ) (l : List Batch) (d : ℕ) :=
  let p := proposals (radix n)
  let t := cartTags p.value l
  let f := wireList n l d
  let ts := useTags t (tags (radix n) l) (cartTags_eq ..)
  let v := cross ts f.value
  (⟨v, p.bits+t.bits+f.bits+expandFee ts.length f.value.length⟩ :
    Invoice (List ({j // j ∈ tags (radix n) l} × Wire (grid n l) d)))

theorem wheel_eq (n : ℕ) (l : List Batch) (d : ℕ) :
    (wheel n l d).value = cross (tags (radix n) l).attach (wires (grid n l) d) := by
  simp only [wheel,useTags_eq,wireList_eq]

theorem wheel_count (n : ℕ) (l : List Batch) :
    (wheel n l (arity n l)).value.length = price n l := by
  rw [wheel_eq,cross_length,List.length_attach,PackedRestriction.tags_length,
    PackedRestriction.wire_count]
  rfl

def wheelPrice (n W : ℕ) :=
  proposalPrice n + (4+n^6*expandMax W) + wireRowsPrice n W + expandMax W

theorem wheel_le (hl : l.length ≤ n^6) (hs : mass l ≤ n^100)
    (p : 0 < price n l) (h : price n l ≤ W) :
    (wheel n l (arity n l)).bits ≤ wheelPrice n W := by
  rw [← wheel_count,wheel_eq,cross_length,List.length_attach] at p h
  obtain ⟨⟨a,b⟩,⟨c,d⟩⟩ := split_le p h
  have y := (cartTags_le _ a b).trans (Nat.add_le_add_left (Nat.mul_le_mul_right _ hl) 4)
  have z := wireList_le hl hs ((columns_le _ _).trans hs) c d
  simp only [wheel,useTags_eq,List.length_attach,wireList_eq]
  exact Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (proposals_le n) y) z) (expand_le p h)

end ThinMatmul.ChainRows.Prefix.HistoryCost.WireCost
