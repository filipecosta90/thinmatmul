import ThinMatmul.ScanCost
import ThinMatmul.Execution

/-!
Shared packet scans, the marked-row bound and Lemma A.1. One batch contains w arrays.
The encoder is a single addition circuit with shared intermediate wires.
The hypotheses on the packet left inverse and on the individual scans
are kept separate from the proof that the composition is correct.
-/

namespace ThinMatmul.PacketRecovery
open Lean.Grind ThinMatmul.CyclicScans ThinMatmul.ScanCost

universe u
variable {K : Type u} [CommRing K] {I J O : Type}

/-- Each gate adds two existing wires. The new wire is named none and
the old wires are named some i. The final wiring may output zero. -/
inductive Adder (O : Type) : Type → Type 1
  | finish {J : Type} (out : O → Option J) : Adder O J
  | step {J : Type} (i j : J) (next : Adder O (Option J)) : Adder O J

namespace Adder

def cost : {J : Type} → Adder O J → Nat
  | _, .finish _ => 0
  | _, .step _ _ next => 1 + next.cost

/-- Bind the fresh value before returning the enlarged wire lookup. -/
def push (x : J → K) (v : K) : Option J → K := fun m => m.elim v x

def eval : {J : Type} → Adder O J → (J → K) → O → K
  | _, .finish out, x => fun o => (out o).elim 0 x
  | _, .step i j next, x => next.eval (push x (x i + x j))

/-- Encoding arrays coordinate by coordinate commutes with evaluating
any additive row of the scan, even with sharing in the encoder. -/
theorem commute (c : Adder O J) (f : (I → K) → K)
    (hz : f (fun _ => 0) = 0)
    (ha : ∀ x y, f (fun i => x i + y i) = f x + f y)
    (X : J → I → K) (o : O) :
    f (fun i => c.eval (fun j => X j i) o) = c.eval (fun j => f (X j)) o := by
  induction c with
  | finish out =>
    simp only [eval]
    cases out o
    · exact hz
    · rfl
  | step a b next ih =>
    simp only [eval]
    let Y := fun (j : Option _) (i : I) => j.elim (X a i + X b i) (fun k => X k i)
    have eq : (fun j => f (Y j)) =
        (fun j : Option _ => j.elim (f (X a) + f (X b)) (fun k => f (X k))) := by
      funext j
      cases j
      · exact ha (X a) (X b)
      · rfl
    have h := ih Y
    rw [eq] at h
    exact h

end Adder

variable {w d D : Nat}

abbrev Symbol (d D : Nat) := Fin d × Fin D
abbrev Encoder (w d D : Nat) := Adder (Symbol d D) (Fin w)
abbrev Decoder (K : Type u) (w d D : Nat) := Fin w → Symbol d D → K

def symbols (d D : Nat) := (Schedule.fin d).pair (Schedule.fin D)

/-- Dense decoding reads only the packets selected by good. -/
def decode (C : Decoder K w d D) (good : Nat → Bool)
    (y : Symbol d D → K) (j : Fin w) : K :=
  ((symbols d D).entries.map (fun s =>
    if good s.1.val then C j s * y s else 0)).sum

/-- This is the algebraic requirement on a single packet decoder, for
a fixed set of available packets and all vectors of scalar inputs. -/
def LeftInverse (E : Encoder w d D) (C : Decoder K w d D) (good : Nat → Bool) : Prop :=
  ∀ x : Fin w → K, ∀ j, decode C good (E.eval x) j = x j

theorem decode_congr (C : Decoder K w d D) (good : Nat → Bool)
    (x y : Symbol d D → K) (h : ∀ s, good s.1.val = true → x s = y s) (j : Fin w) :
    decode C good x j = decode C good y j := by
  unfold decode
  congr 2
  funext s
  split
  · rw [h _ ‹_›]
  · rfl

/-- There is just one encoded packet per start. A scan invoked at
start i computes its outputs on one symbol of packet i. -/
def recover (E : Encoder w d D) (C : Decoder K w d D)
    (good : Nat → Bool) (scan : Fin d → (I → K) → K)
    (X : Fin w → I → K) (j : Fin w) : K :=
  decode C good (fun s => scan s.1 (fun i => E.eval (fun k => X k i) s)) j

/-- Successful starts may differ from row to row. No equality between
a scan value at a failed start and the target row is required. -/
theorem recover_eq (E : Encoder w d D) (C : Decoder K w d D)
    (good : Nat → Bool) (inv : LeftInverse E C good)
    (f : (I → K) → K) (hz : f (fun _ => 0) = 0)
    (ha : ∀ x y, f (fun i => x i + y i) = f x + f y)
    (scan : Fin d → (I → K) → K)
    (ok : ∀ s : Fin d, good s.val = true → ∀ x, scan s x = f x)
    (X : Fin w → I → K) (j : Fin w) :
    recover E C good scan X j = f (X j) := by
  unfold recover
  refine (decode_congr C good _ (E.eval (fun k => f (X k))) ?_ j).trans
    (inv (fun k => f (X k)) j)
  intro s hs
  rw [ok s.1 hs]
  exact E.commute f hz ha X s

/-- Supply a decoder for every set of at least k packet positions.
Its condition only concerns the original scalar code. -/
def Threshold (E : Encoder w d D)
    (C : (Nat → Bool) → Decoder K w d D) (k : Nat) : Prop :=
  ∀ good : Nat → Bool, k ≤ (List.range d).countP good → LeftInverse E (C good) good

/-- The mask is determined by the row, without inspecting any array. -/
def mask {R : Type} (mark : R → Bool) (a b d : Nat) (row : List R) : Nat → Bool :=
  succeeds (score a b d (marksOf row mark)) d

theorem marked_inverse {R : Type} (mark : R → Bool)
    (E : Encoder w d D) (C : (Nat → Bool) → Decoder K w d D)
    {a b : Nat} (hb : 0 < b) (code : Threshold E C (cutoff (a*d) (2*b)))
    (row : List R) (len : row.length = d) (want : cutoff (a*d) b ≤ row.countP mark) :
    LeftInverse E (C (mask mark a b d row)) (mask mark a b d row) := by
  apply code
  apply (cutoff_le_iff (by omega : 0 < 2*b)).mpr
  subst d
  exact word_coverage row mark hb want

/-- A concrete table at the end of each arithmetic stage. Building the
tables costs a call to E per input coordinate, and a call to scan per
packet symbol. The row decoder subsequently uses only table lookups. -/
def run [DecidableEq I] (inputs : Schedule I) (E : Encoder w d D)
    (C : (Nat → Bool) → Decoder K w d D) (good : O → Nat → Bool)
    (scan : Fin d → (I → K) → O → K) (X : Fin w → I → K) :
    O → Fin w → K :=
  let enc := inputs.entries.map fun i => (i, E.eval (fun j => X j i))
  let scanned := (symbols d D).entries.map fun s =>
    (s, scan s.1 (fun i => Schedule.lookup i (enc.map (fun t => (t.1, t.2 s)))))
  fun row => decode (C (good row)) (good row)
    (fun s => Schedule.lookup s (scanned.map (fun t => (t.1, t.2 row))))

theorem run_eq [DecidableEq I] (inputs : Schedule I) (E : Encoder w d D)
    (C : (Nat → Bool) → Decoder K w d D) (good : O → Nat → Bool)
    (scan : Fin d → (I → K) → O → K) (X : Fin w → I → K) (row : O) (j : Fin w) :
    run inputs E C good scan X row j =
      recover E (C (good row)) (good row) (fun s x => scan s x row) X j := by
  unfold run recover
  simp only [List.map_map, Function.comp_def, Schedule.lookup_map]

/-- One run recovers all marked words from their own sets of successful
starts. The scan hypothesis only covers requested rows on successful starts. -/
theorem marked_recovery {R : Type} [DecidableEq I] (inputs : Schedule I)
    (mark : R → Bool) (E : Encoder w d D)
    (C : (Nat → Bool) → Decoder K w d D) {a b : Nat}
    (hb : 0 < b) (code : Threshold E C (cutoff (a*d) (2*b)))
    (target : List R → (I → K) → K)
    (hz : ∀ row, target row (fun _ => 0) = 0)
    (ha : ∀ row x y, target row (fun i => x i + y i) = target row x + target row y)
    (scan : Fin d → (I → K) → List R → K)
    (ok : ∀ row, row.length = d → cutoff (a*d) b ≤ row.countP mark →
      ∀ s : Fin d, mask mark a b d row s.val = true → ∀ x, scan s x row = target row x)
    (X : Fin w → I → K)
    (row : List R) (len : row.length = d) (want : cutoff (a*d) b ≤ row.countP mark)
    (j : Fin w) :
    run inputs E C (mask mark a b d) scan X row j = target row (X j) := by
  rw [run_eq]
  exact recover_eq E _ _ (marked_inverse mark E C hb code row len want)
    (target row) (hz row) (ha row) _ (ok row len want) X j

/-! ### Arithmetic budgets

There are d starts and D symbols per start. Each encoded input
coordinate uses E.cost additions. One symbol consumes one individual scan.
For each requested row and each original array, dense decoding uses at
most one multiplication by a constant and one addition per symbol.
-/

def batchCost (E : Encoder w d D) (coordinates rows scanCost : Nat) : Nat :=
  coordinates * E.cost + (symbols d D).size * scanCost +
  rows * w * (symbols d D).size * 2

theorem batch_bound (E : Encoder w d D) (coordinates rows scanCost L c : Nat)
    (hp : 0 < D) (hl : 0 < L) (hw : w ≤ d)
    (he : E.cost ≤ c * d) (hs : scanCost ≤ 2 * (coordinates * L))
    (hr : rows * 2^d ≤ coordinates) :
    batchCost E coordinates rows scanCost ≤ (c+4) * d * D * coordinates * L := by
  have hw' : w ≤ 2^d := Nat.le_trans hw (Nat.le_of_lt (Nat.lt_two_pow_self))
  have hr' : rows * w ≤ coordinates :=
    Nat.le_trans (Nat.mul_le_mul_left rows hw') hr
  have e : coordinates * E.cost ≤ c * d * D * coordinates * L := by
    calc
      _ ≤ coordinates * (c*d) := Nat.mul_le_mul_left _ he
      _ ≤ coordinates * (c*d) * D := Nat.le_mul_of_pos_right _ hp
      _ ≤ coordinates * (c*d) * D * L := Nat.le_mul_of_pos_right _ hl
      _ = _ := by simp [Nat.mul_comm, Nat.mul_left_comm]
  have s : d * D * scanCost ≤ 2 * d * D * coordinates * L := by
    calc
      _ ≤ d * D * (2 * (coordinates * L)) := Nat.mul_le_mul_left _ hs
      _ = _ := by simp [Nat.mul_comm, Nat.mul_left_comm, Nat.mul_assoc]
  have t : rows * w * (d*D) * 2 ≤ 2 * d * D * coordinates * L := by
    calc
      _ ≤ coordinates * (d*D) * 2 :=
        Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ hr')
      _ ≤ coordinates * (d*D) * 2 * L := Nat.le_mul_of_pos_right _ hl
      _ = _ := by simp [Nat.mul_comm, Nat.mul_left_comm, Nat.mul_assoc]
  simp only [batchCost, symbols, Schedule.size_pair, Schedule.size_fin]
  exact Nat.le_trans (Nat.add_le_add (Nat.add_le_add e s) t) (by grind)

theorem batch_count {B : Nat} (_hw : 0 < w) (ratio : d ≤ 8*w)
    (small : w ≤ d) (many : d ≤ B) : cutoff B w * d ≤ 16 * B := by
  have g : cutoff B w * w ≤ B + w := by
    unfold cutoff
    have h := Nat.div_mul_le_self (B+w-1) w
    omega
  calc
    _ ≤ cutoff B w * (8*w) := Nat.mul_le_mul_left _ ratio
    _ = 8 * (cutoff B w * w) := by rw [Nat.mul_left_comm]
    _ ≤ 16 * B := by omega

/-- The ceilings for the number of batches include a possibly padded
last batch. D can be chosen of order 1/χ as in Lemma A.2. -/
theorem shared_bound (E : Encoder w d D) (coordinates rows scanCost L c B : Nat)
    (hp : 0 < D) (hl : 0 < L) (hw : 0 < w) (ratio : d ≤ 8*w) (small : w ≤ d)
    (many : d ≤ B) (he : E.cost ≤ c * d) (hs : scanCost ≤ 2 * (coordinates * L))
    (hr : rows * 2^d ≤ coordinates) :
    cutoff B w * batchCost E coordinates rows scanCost ≤
      (c+4) * (16*B) * D * coordinates * L := by
  calc
    _ ≤ cutoff B w * ((c+4) * d * D * coordinates * L) :=
      Nat.mul_le_mul_left _ (batch_bound E coordinates rows scanCost L c hp hl small he hs hr)
    _ = (c+4) * (cutoff B w * d) * D * coordinates * L := by
      simp [Nat.mul_comm, Nat.mul_left_comm, Nat.mul_assoc]
    _ ≤ _ := Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _
      (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ (batch_count hw ratio small many))))

theorem marked_cost {R : Type} (rows : List R) (mark : R → Bool)
    {a b m r : Nat} (ha : 0 < a) (hb : 0 < b)
    (hm : rows.countP (fun x => !mark x) = m)
    (hr : rows.countP mark = r) (gap : 16^b * r^a ≤ m^a)
    (E : Encoder w d D) (L c B : Nat)
    (hp : 0 < D) (hl : 0 < L) (hw : 0 < w) (ratio : d ≤ 8*w) (small : w ≤ d)
    (many : d ≤ B) (he : E.cost ≤ c * d) :
    cutoff B w * batchCost E (m^d) (count rows mark a b d)
      (work (retained rows mark a b) m L d) ≤ (c+4) * (16*B) * D * m^d * L := by
  apply shared_bound _ _ _ _ _ _ _ hp hl hw ratio small many he
  · apply work_bound
    intro j _
    exact Nat.le_trans (Nat.mul_le_mul_right _ (retained_le rows mark hb j))
      (word_counts rows mark ha hb hm hr gap j).2
  · exact Nat.le_trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by decide : 2 ≤ 8) d))
      (word_counts rows mark ha hb hm hr gap d).1

end ThinMatmul.PacketRecovery
