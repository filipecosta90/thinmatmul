import RamSetup

/-! A dispatch slot covers reading a record, addressing its two
operands, and writing the result. The 128 scalar operations also
cover two masked interval reads and a stitch for each I/O cell.
The instruction lists nested in the slot are charged separately.
Preprocessing and expansion of the multiplication table are charged
before any matrix data are read. -/
namespace ThinMatmul.WordRAM
open PackedRam (width width_bounds lanes lane_bits blocks blocks_bounds blocks_min)
open Finset (range)

variable {A B : Type} {s t n m N h u v C : ℕ}
variable [AddCommGroup A]
variable {g : ℕ}

open Straight
variable {I J O : Type} {a b c W : ℕ} {l : List (Digit A)} {p : Chip C}
open scoped Classical
noncomputable section

open PackedRam (rowOrder adjacent left matrix)


def InBounds (m n : ℕ) : Port → Prop
  | none => True
  | some (.inl i) => i < m
  | some (.inr j) => j < n

def SourceFits (m : ℕ) (p : List Line) :=
  ∀ f ∈ p, InBounds m p.length f.2.1 ∧ InBounds m p.length f.2.2

def Program.Fits (F : Program) (a b c : ℕ) : Prop :=
  SourceFits (a*b) F.X ∧ SourceFits (b*c) F.Y ∧ SourceFits F.middle.length F.Z ∧
  (∀ v ∈ F.middle, InBounds (a*b) F.X.length v.1 ∧ InBounds (b*c) F.Y.length v.2) ∧
  (∀ i ∈ F.send, InBounds F.middle.length F.Z.length i) ∧ F.send.length = a*c

theorem number_fits (s : Schedule I) (n : ℕ) (w : Wire I) :
    InBounds s.size n (number s n w) := by
  rcases w with _ | (i|j)
  · trivial
  · exact List.idxOf_lt_length_iff.mpr (s.covers i)
  · rw [number]
    split <;> simp [InBounds, *]

theorem taps_fit (s : Schedule I) (Q : Straight.Add I O) :
    SourceFits s.size (taps s Q) := by
  intro f h
  obtain ⟨v,_,rfl⟩ := List.mem_map.mp h
  rw [taps,List.length_map]
  exact ⟨number_fits ..,number_fits ..⟩

theorem machine_fits (Q : MM a b c) : (machine Q).Fits a b c := by
  have sz (u v : ℕ) : (row u v).size = u*v := by simp [row]
  unfold machine lower Program.Fits
  dsimp only
  rw [List.length_map,List.length_map]
  rw [← sz a b,← sz b c,← sz a c]
  refine ⟨taps_fit _ _,taps_fit _ _,taps_fit _ _,?_,?_,rfl⟩
  · intro v hv
    obtain ⟨u,_,rfl⟩ := List.mem_map.mp hv
    rw [taps,List.length_map,taps,List.length_map]
    exact ⟨number_fits ..,number_fits ..⟩
  · intro i hi
    obtain ⟨v,_,rfl⟩ := List.mem_map.mp hi
    rw [taps,List.length_map]
    exact number_fits ..

def Chip.slot (p : Chip C) :=
  128 + p.pad.cost + p.remove.cost + (p.add false).cost + (p.add true).cost + p.mul.cost

def Program.moves (F : Program) (g a b c : ℕ) :=
  a*b + b*blocks c g + F.work + F.send.length + blocks (a*c) g

def Program.time (F : Program) (p : Chip C) (h g d a b c : ℕ) :=
  p.init.time h + 128 * (g + (g*d)*(g*d)) + p.slot * F.moves g a b c

theorem chip_slot (fast : p.Small h) : p.slot ≤ 128 + 5*unitCost C := by
  obtain ⟨_,_,_,ad,_⟩ := fast
  have := ad true
  have := ad false
  unfold Chip.slot
  omega

variable {D : ℕ}

theorem movement (hg : 0 < g) (rows : b ≤ a) (cols : b ≤ blocks c g)
    (Q : MM a b (blocks c g)) (work : Q.work ≤ D*(a*blocks c g)) :
    (machine Q).moves g a b c ≤ (D+4) * (a*blocks c g) := by
  have x := Nat.mul_le_mul_left a cols
  have y := Nat.mul_le_mul_right (blocks c g) rows
  have out : blocks (a*c) g ≤ a*blocks c g :=
    blocks_min hg (by rw [mul_assoc];exact Nat.mul_le_mul_left _ (blocks_bounds c hg).1)
  have send := (machine_fits Q).2.2.2.2.2
  rw [Program.moves,send,machine,work_lower,add_mul D]
  omega

def rate (C D : ℕ) :=
  early (2*C) + 128*(1+C*C) + (128+5*unitCost (2*C))*(D+4)

def tariff (C D : ℕ) := rate C D * 4

theorem setup_amortized (hh : 0 < h) (budget : 2^(16*h) ≤ a*c)
    (hs : 0 < s) (size : s ≤ C*h) (d : ℕ) (hd : d ≤ s)
    {u : Chip (2*C)} (fast : u.Small h) :
    u.init.time h + 128 * (lanes h s + (lanes h s*d)*(lanes h s*d)) ≤
      (early (2*C) + 128*(1+C*C)) * (a*blocks c (lanes h s)) := by
  have lo := minimum_area hh s budget
  have le := (Nat.lt_two_pow_self (n:=h)).le
  have hi : 2^h ≤ (2:ℕ)^(5*h) := Nat.pow_le_pow_right (by decide) (by omega)
  have product : lanes h s*d ≤ C*2^h := (Nat.mul_le_mul_left _ hd).trans
    ((lane_bits hs size).2.trans (Nat.mul_le_mul_left _ le))
  have t : 2^h*2^h ≤ (2:ℕ)^(5*h) := by
    rw [← pow_add]
    exact Nat.pow_le_pow_right (by decide) (by omega)
  rw [add_mul,mul_assoc 128,add_mul 1,one_mul]
  refine Nat.add_le_add (fast.1.trans ((setup_bound ..).trans (Nat.mul_le_mul_left _ lo)))
    (Nat.mul_le_mul_left _ (Nat.add_le_add (((small_groups hh s).trans le).trans (hi.trans lo)) ?_))
  apply Nat.le_trans (Nat.mul_le_mul product product)
  rw [mul_mul_mul_comm]
  exact Nat.mul_le_mul_left _ (t.trans lo)

theorem time_bound (hh : 0 < h) (budget : 2^(16*h) ≤ a*c)
    (hs : 0 < s) (size : s ≤ C*h) (d : ℕ) (hd : d ≤ s)
    {u : Chip (2*C)} (fast : u.Small h)
    (rows : b ≤ a) (cols : b ≤ blocks c (lanes h s))
    (Q : MM a b (blocks c (lanes h s))) (work : Q.work ≤ D*(a*blocks c (lanes h s))) :
    (machine Q).time u h (lanes h s) d a b c ≤ rate C D * (a*blocks c (lanes h s)) := by
  rw [Program.time,rate,add_mul,mul_assoc (128+_)]
  exact Nat.add_le_add (setup_amortized hh budget hs size d hd fast)
    (Nat.mul_le_mul (chip_slot fast) (movement (PackedRam.lanes_pos ..) rows cols Q work))

end
end ThinMatmul.WordRAM
