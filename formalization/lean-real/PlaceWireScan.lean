import PlaceWireMark
import PlaceWireRoom

/-! Rank and source selection by one traversal of the terminal list.
Every visited row executes the full paid return reader. The source
test compares both the history and the carried coordinates. -/
set_option autoImplicit false
set_option maxHeartbeats 1000000
set_option maxRecDepth 4800
namespace ThinMatmul.ChainRows.Prefix.HistoryCost.WireCost
open IntegralAlgebra.VectorBranch (On Selected)
open MultiState (Coord schedule)
open PackedHistory (Batch History)
open LiveCap.Computed.Unrank
variable {l : List Batch} {s I U V X B : ℕ} {Z A : Type}
    {zs : List Z} {ys : List (Coord I U V s)}

abbrev SourceRead (Z : Type) (l : List Batch) (I U V s : ℕ) :=
  Z → Invoice (Reading l I U V s)

def firstRank (g : SourceRead Z l I U V s) : List Z → Invoice (History l)
  | [] => ⟨seed l,4*l.length+4⟩
  | z::zs =>
    let x := g z
    if x.value.2.2 then ⟨x.value.1,x.bits+8⟩
    else let u := firstRank g zs; ⟨u.value,x.bits+8+u.bits⟩

def rankFee (len rows B : ℕ) := rows*(B+8)+(4*len+4)

theorem firstRank_ok (g : SourceRead Z l I U V s) (q : Query (Coord I U V s) Z l)
    (eq : ∀ z, (g z).value = (q.hist z,q.addr z,q.test z)) (zs : List Z)
    (le : ∀ z ∈ zs, (g z).bits ≤ B) :
    (firstRank g zs).value = q.rank zs ∧ (firstRank g zs).bits ≤ rankFee l.length zs.length B := by
  unfold Query.rank rankFee
  induction zs with
  | nil => exact ⟨rfl,by simp [firstRank]⟩
  | cons z zs ih =>
    have a := le z List.mem_cons_self
    obtain ⟨e,b⟩ := ih (fun i hi => le i (List.mem_cons_of_mem _ hi))
    cases h : q.test z <;>
      simp only [firstRank,eq,List.find?,h,Bool.false_eq_true,ite_false,ite_true,
        Option.map_some,Option.getD_some,e,List.length_cons,Nat.succ_mul zs.length] <;> exact ⟨trivial, by omega⟩

def pick (g : A → Invoice Bool) : List A → Invoice (Option A)
  | [] => ⟨none,2⟩
  | z::zs =>
    let x := g z
    if x.value then ⟨some z,x.bits+8⟩
    else let u := pick g zs; ⟨u.value,x.bits+8+u.bits⟩

theorem pick_ok (g : A → Invoice Bool) (f : A → Bool) (eq : ∀ z, (g z).value = f z)
    (l : List A) (le : ∀ i, (g i).bits ≤ B) :
    (pick g l).value = l.find? f ∧ (pick g l).bits ≤ l.length*(B+8)+2 := by
  induction l with
  | nil => exact ⟨rfl,by simp [pick]⟩
  | cons z l ih =>
    obtain ⟨e,b⟩ := ih
    have a := le z
    cases h : f z <;>
      simp only [pick,eq,List.find?,h,Bool.false_eq_true,ite_false,ite_true,
        e,List.length_cons,Nat.succ_mul l.length] <;> exact ⟨trivial, by omega⟩

def candidate (g : SourceRead Z l I U V s) (r : History l) (y : Coord I U V s) (z : Z) :
    Invoice Bool :=
  let x := g z
  let h := compareRanks x.value.1 r
  let c := equal x.value.2.1 y
  ⟨x.value.2.2 && h.value && c.value,x.bits+tariff h+c.bits+12⟩

def findSource (g : SourceRead Z l I U V s) (r : History l) (y : Coord I U V s)
    (zs : List Z) : Invoice (Option (On zs)) :=
  let w := pick (fun z : On zs => candidate g r y z.val) zs.attach
  ⟨w.value,w.bits+4*zs.length+2⟩

def findFee (len top s X B rows : ℕ) :=
  rows*(B+(8*len+2)*(2*top+1)^2+equalFee s X+12+8)+2+4*rows+2

theorem findSource_ok [DecidableEq (Coord I U V s)]
    (g : SourceRead Z l I U V s) (q : Query (Coord I U V s) Z l)
    (eq : ∀ z, (g z).value = (q.hist z,q.addr z,q.test z))
    (le : ∀ z ∈ zs, (g z).bits ≤ B)
    (sm : ∀ z ∈ zs, Small X (q.addr z))
    (r : Selected 0 (q.rank zs)) (y : On ys) (sy : Small X y.val) :
    (findSource g r.val y.val zs).value = q.query zs r y ∧
    (findSource g r.val y.val zs).bits ≤ findFee l.length (height l) s X B zs.length := by
  let f := fun z : On zs => q.test z.val && decide (q.hist z.val = r.val) &&
    decide (q.addr z.val = y.val)
  let test := fun z : On zs => candidate g r.val y.val z.val
  have hit (z : On zs) : (test z).value = f z := by
    apply Bool.eq_iff_iff.mpr
    simp only [test,candidate,eq,f,Bool.and_eq_true,compare_eq,equal_ok,decide_eq_true_eq]
  have fee (z : On zs) :
      (test z).bits ≤ B+(8*l.length+2)*(2*height l+1)^2+equalFee s X+12 := by
    simp only [test,candidate,eq]
    exact Nat.add_le_add_right (Nat.add_le_add (Nat.add_le_add (le _ z.property)
      (compare_price _ _)) (equal_cost (sm _ z.property) sy)) 12
  have u := pick_ok test f hit zs.attach fee
  rw [List.length_attach] at u
  exact ⟨u.1,Nat.add_le_add_right (Nat.add_le_add_right u.2 _) _⟩

end ThinMatmul.ChainRows.Prefix.HistoryCost.WireCost
