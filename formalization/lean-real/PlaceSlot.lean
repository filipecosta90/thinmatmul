import PlaceNumber

/-! The two packed integers, the returned y coordinate and the sum
giving z are computed at the queried column. The box condition gives
a uniform bit bound, including columns outside the box. -/
set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace ThinMatmul.ChainRows.Prefix.HistoryCost.Mask
open PackedHistory (Batch Rank History)
open PackedRestriction (Dot Slot returning place)
open Word
open SingleRun (radix)
open Population (ell)
variable {l : List Batch} {B H N S n d : ℕ}

def coord (B : ℕ) (x : History l) (a : Fin 3) (q : Dot) (i : ℕ) : Invoice (ℤ × ℤ × ℤ) :=
  let r := ticket B x a i
  let s := ticket B x (a+1) i
  let y := put (q.1 i)
  let z := plus s.1 (put (q.2 i))
  ⟨(r.1.val,y.val,z.val),r.2+s.2+y.size+z.size^3⟩

def coordSize (H N : ℕ) := packSize H N + (H+1) + 1
def coordFee (H N S : ℕ) := ticketPrice H N S + ticketPrice H N S + (H+1) + (coordSize H N)^3

def placed (B : ℕ) (x : History l) (a : Fin 3) (q : Dot) : Slot :=
  let r := fun i => (coord B x a q i).value
  (fun i => (r i).1,fun i => (r i).2.1,fun i => (r i).2.2)

theorem placed_eq (B : ℕ) (x : History l) (a : Fin 3) (q : Dot) :
    placed B x a q = PackedRestriction.place B x a q := by
  simp only [placed,coord,ticket,read_eq,packDigits_eq,plus,put,PackedRestriction.place,PackedHistory.numbers,
    PackedHistory.empty,List.nil_append]
  rfl

def DotBound (H : ℕ) (q : Dot) := ∀ i, (q.1 i).natAbs ≤ 2^H ∧ (q.2 i).natAbs ≤ 2^H

theorem coord_ok (hb : 4 ≤ B) (sb : B ≤ 2^H) (x : History l) (a : Fin 3) {q : Dot}
    (hl : l.length ≤ N) (sm : mass l ≤ S) (h : DotBound H q) :
    slotBound (coordSize H N) (placed B x a q) ∧
    ∀ i, (coord B x a q i).bits ≤ coordFee H N S := by
  have len (i : ℕ) :
      (plus (ticket B x (a+1) i).1 (put (q.2 i))).size ≤ coordSize H N :=
    Nat.add_le_add_right (Nat.add_le_add (ticket_ok hb sb x (a+1) i hl sm).2.1
      (put_size (h i).2)) 1
  constructor
  · intro i
    refine ⟨(ticket B x a i).1.small.trans (Nat.pow_le_pow_right (by decide) ?_),
      (h i).1.trans (Nat.pow_le_pow_right (by decide) ?_),
      (plus (ticket B x (a+1) i).1 (put (q.2 i))).small.trans
        (Nat.pow_le_pow_right (by decide) (len i))⟩
    · exact (ticket_ok hb sb x a i hl sm).2.1.trans (by unfold coordSize;omega)
    · unfold coordSize;omega
  · intro i
    exact Nat.add_le_add (Nat.add_le_add (Nat.add_le_add
      (ticket_ok hb sb x a i hl sm).2.2 (ticket_ok hb sb x (a+1) i hl sm).2.2)
      (put_size (h i).1)) (Nat.pow_le_pow_left (len i) _)

def inputWidth (n N : ℕ) := 40*ell n*N + 40*ell n

theorem radix_fit (n N : ℕ) : radix n ≤ 2^inputWidth n N :=
  Nat.pow_le_pow_right (by decide) (Nat.le_add_left ..)

theorem right_fit (n : ℕ) (a : Fin 3) (i : ℕ) (hl : l.length ≤ N) :
    SingleRun.right n l a i ≤ 2^inputWidth n N := by
  have t : PackedHistory.lengths (radix n) l a i ≤ N := List.countP_le_length.trans hl
  have m := Nat.mul_le_mul_left (40*ell n) t
  rw [SingleRun.right,inputWidth]
  split
  · exact Nat.two_pow_pos _
  split
  · exact Nat.pow_le_pow_right (by decide) (by omega)
  · rw [SingleRun.left,PackedRestriction.sizes,radix,← pow_mul,← pow_add]
    exact Nat.pow_le_pow_right (by decide) (by unfold radix at m; omega)

theorem dot_bound {q : Dot} {a : Fin 3} (hl : l.length ≤ N)
    (hq : q ∈ returning d (SingleRun.right n l) a) : DotBound (inputWidth n N) q := by
  have e {b : Fin 3} {u : PackedRestriction.Row}
      (hu : u ∈ PackedRestriction.box (SingleRun.right n l b) d) (i : ℕ) :
      (u i).natAbs ≤ 2^inputWidth n N := by
    obtain ⟨f,g⟩ := PackedRestriction.box_spec.mp hu
    by_cases h : i < d
    · have := f i h
      have := right_fit n b i hl
      omega
    · rw [g i (by omega)]
      exact Nat.zero_le _
  obtain ⟨c,t⟩ := PackedDigit.mem_cross.mp hq
  exact fun i => ⟨e c i,e t i⟩

end ThinMatmul.ChainRows.Prefix.HistoryCost.Mask
