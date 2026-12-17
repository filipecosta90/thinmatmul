import ThinMatmul.PackedHistoryDigits
import ThinMatmul.PackedDigitSum

/-!
Each residue is computed from local data. The held leg sees only its
integer. The y-reader uses its own higher digits and its own proposal.
The z-reader only needs the proposal and output index. The denominators
are determined by the batch schedule, even when suffixes disagree.
-/
namespace ThinMatmul.PackedHistory
open PackedDigit

variable {B : Nat} {b : Batch} {l : List Batch}

abbrev Integers := Fin 3 → Nat → Int

def numbers (B : Nat) (p : Columns) (x : History l) : Integers :=
  fun a i => value B (p a i ++ stream B x a i)

theorem numbers_push (B : Nat) (p : Columns) (r : Rank b) (x : History l) :
    numbers B p (l := b::l) (r,x) = numbers B (push B p r) x := by
  funext a i
  simp [numbers, push, stream]

/-- Pair of the scale and a single numerator before summation. -/
abbrev Term := Int × Int

def aggregate : List Term → Term
  | [] => (1, 0)
  | (t,u)::l =>
    let v := aggregate l
    (t*v.1, 2*u*v.1 + t*v.2)

def localLeg (B : Nat) (w : List Term) :=
  let v := aggregate w
  v.2 / ((B:Int) * v.1)

def term (B : Nat) (f : Int → Digit → Int) (a : Digit) : Term := (scale B a, f B a)

theorem aggregate_terms (B : Nat) (f : Int → Digit → Int) (w : List Digit) :
    aggregate (w.map (term B f)) = (Sum.common B w, Sum.numerator B f w) := by
  induction w with
  | nil => rfl
  | cons a w ih =>
    rw [List.map_cons, term, aggregate, ih]
    rfl

theorem localLeg_terms (B : Nat) (f : Int → Digit → Int) (w : List Digit) :
    localLeg B (w.map (term B f)) = Sum.leg B f w := by
  unfold localLeg
  rw [aggregate_terms]
  rfl

def ts (B : Nat) (l : List Batch) (b : Batch) (i : Nat) :=
  (B:Int)^lengths B l b.held i

def xTerm (B : Nat) (l : List Batch) (b : Batch) (X : Integers) (i : Nat) : Term :=
  (ts B l b i, held B (ts B l b i) (X b.held i))

def yTerm (B : Nat) (l : List Batch) (p : Columns) (h : Rank b) (Y : Integers) (i : Nat) : Term :=
  (ts B l b i, readerY B (ts B l b i) (Y b.held i) (value B (p b.held i)) (digit B h i))

def zTerm (B : Nat) (l : List Batch) (h : Rank b) (Z : Integers) (i : Nat) : Term :=
  (ts B l b i, readerZ B (Z b.held i) (digit B h i))

def residue (B : Nat) (b : Batch) (f : Nat → Term) :=
  localLeg B ((List.range (width B b)).map f) % Sum.modulus B

def surviving (B : Nat) (l : List Batch) (p : Columns) (h g : Rank b) (X Y Z : Integers) :=
  (Sum.schedule B).count (residue B b (xTerm B l b X),
    residue B b (yTerm B l p h Y), residue B b (zTerm B l g Z))

def proposal (B : Nat) (p : Columns) (r h : Rank b) (x : History l) (Y : Integers)
    (i : Nat) : Digit :=
  ⟨value B (p b.held i), digit B r i, stream B x b.held i, digit B h i, Y b.held i⟩

variable (p : Columns) (r h : Rank b) (x : History l) (Y : Integers)

theorem proposal_scale (i : Nat) :
    scale B (proposal B p r h x Y i) = ts B l b i := by
  simp only [proposal, scale, ts, stream_length]

theorem proposal_packed {i : Nat} (hi : i < width B b) :
    packed B (proposal B p r h x Y i) = numbers B p (l := b::l) (r,x) b.held i := by
  simp only [numbers, stream, chunk, hi, and_self, ↓reduceIte, List.singleton_append,
    value_append, value, List.length_cons, Int.pow_succ, packed, proposal, scale]
  grind

theorem proposal_valid (hb : 4 ≤ B) (i : Nat) :
    Valid B (proposal B p r h x Y i) :=
  ⟨allowed hb r i, allowed hb h i, stream_allowed hb x b.held i⟩

theorem residue_eq (B : Nat) (b : Batch) (f : Int → Digit → Int)
    (g : Nat → Term) (d : Nat → Digit) (eq : ∀ i < width B b, g i = term B f (d i)) :
    residue B b g =
      Sum.leg B f ((List.range (width B b)).map d) % Sum.modulus B := by
  rw [residue, ← localLeg_terms B, List.map_map]
  congr 2
  exact List.map_congr_left fun i hi => eq i (List.mem_range.mp hi)

/-- A batch with agreeing readers compares complete ranks, with no
restriction on any of the three histories after the current batch. -/
theorem batch_test (hb : 4 ≤ B) (small : width B b ≤ B) (X Z : Integers)
    (hx : ∀ i, X b.held i = numbers B p (l := b::l) (r,x) b.held i)
    (hz : ∀ i, Z b.held i = X b.held i + Y b.held i) :
    surviving B l p h h X Y Z = if r = h then 1 else 0 := by
  let d := proposal B p r h x Y
  let w := (List.range (width B b)).map d
  have e : surviving B l p h h X Y Z = Sum.test B w := by
    unfold surviving
    rw [residue_eq B b Sum.x _ d, residue_eq B b Sum.y _ d, residue_eq B b Sum.z _ d]
    · rfl
    · intro i hi
      simp only [zTerm, term, Sum.z, d, proposal_scale, hz, hx, proposal_packed p r h x Y hi]
      rfl
    · intro i _
      simp only [yTerm, term, Sum.y, d, proposal_scale]
      rfl
    · intro i hi
      simp only [xTerm, term, Sum.x, d, proposal_scale, hx, proposal_packed p r h x Y hi]
  have valid : ∀ a ∈ w, Valid B a := by
    intro a ha
    obtain ⟨i, _, rfl⟩ := List.mem_map.mp ha
    exact proposal_valid p r h x Y hb i
  have eq : w.all (fun a => decide (a.v = a.h)) = true ↔ r = h := by
    simp only [w, List.all_map, List.all_eq_true, Function.comp_apply, decide_eq_true_eq,
      List.mem_range]
    exact ⟨digit_injective hb, fun e i _ => congrArg (fun a => digit B a i) e⟩
  rw [e, Sum.correct B (by omega) w (by simpa [w] using small) valid]
  simp only [eq]

end ThinMatmul.PackedHistory
