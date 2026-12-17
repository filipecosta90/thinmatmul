import ThinMatmul.ScalingCost

/-!
Crop the block algorithm back to ordinary matrices. The code numbers
all indices in block-major order by their position in a finite list.
Padding and projection use only reads, zero and wiring.
-/
namespace ThinMatmul.Crop
open Lean.Grind ThinMatmul.ScanCircuit ThinMatmul.WeightedRows
open ThinMatmul.PowerFormula
universe u
variable {K : Type u} {I J : Type} {b n k d N m : Nat}

def digits (b d : Nat) := words (List.finRange b) d

@[simp] theorem digits_length (b d : Nat) : (digits b d).length = b^d := by
  simp [digits, words_length]

theorem digits_nodup (b d : Nat) : (digits b d).Nodup :=
  words_nodup _ (List.nodup_finRange _) d

theorem digits_len {l : List (Fin b)} (h : l ∈ digits b d) : l.length = d :=
  ((mem_words _ _ _).mp h).1

def blocks (n b d : Nat) :=
  (List.finRange n).flatMap (fun i => (digits b d).map (i, ·))

@[simp] theorem blocks_length (n b d : Nat) :
    (blocks n b d).length = b^d * n := by
  simp [blocks, List.length_flatMap, List.map_const', List.sum_replicate_nat, Nat.mul_comm]

theorem block_digits {p : Fin n × List (Fin b)} (hp : p ∈ blocks n b d) :
    p.2.length = d := by
  obtain ⟨i,_,h⟩ := List.mem_flatMap.mp hp
  obtain ⟨s,hs,rfl⟩ := List.mem_map.mp h
  exact digits_len hs

theorem blocks_nodup (n b d : Nat) : (blocks n b d).Nodup := by
  have h := List.nodup_finRange n
  unfold blocks
  generalize List.finRange n = l at *
  induction l with
  | nil => simp
  | cons i l ih =>
    obtain ⟨hn,hd⟩ := List.nodup_cons.mp h
    rw [List.flatMap_cons, List.nodup_append]
    refine ⟨?_, ih hd, ?_⟩
    · simpa [List.Nodup, List.pairwise_map] using digits_nodup b d
    · intro a ha c hc eq
      obtain ⟨s,_,rfl⟩ := List.mem_map.mp ha
      obtain ⟨j,hj,h⟩ := List.mem_flatMap.mp hc
      obtain ⟨u,_,rfl⟩ := List.mem_map.mp h
      exact hn ((Prod.mk.inj eq).1.symm ▸ hj)

def select (l : List I) (h : N ≤ l.length) (i : Fin N) := l[i.val]'(Nat.lt_of_lt_of_le i.isLt h)

theorem member (l : List I) (h : N ≤ l.length) (i : Fin N) :
    select l h i ∈ l := List.getElem_mem _

theorem number [BEq I] [LawfulBEq I] (l : List I) (nd : l.Nodup) (h : N ≤ l.length)
    (i : Fin N) : l.idxOf (select l h i) = i.val :=
  nd.idxOf_getElem _ _

theorem positions [BEq I] [LawfulBEq I] (l : List I) (nd : l.Nodup) :
    l.map (fun i => l.idxOf i) = List.range l.length := by
  apply List.ext_getElem (by simp)
  intro i hi hj
  simp only [List.getElem_map, List.getElem_range, nd.idxOf_getElem]

theorem fin_positions (n : Nat) :
    (List.finRange n).map (fun i => i.val) = List.range n := by
  apply List.ext_getElem (by simp)
  intro i hi hj
  simp [List.getElem_finRange]

variable [CommRing K]

theorem truncate {n : Nat} (f : Nat → K) (zero : ∀ j ≥ N, f j = 0) (h : N ≤ n) :
    sumOn (List.range n) f = sumOn (List.range N) f := by
  induction n with
  | zero => have : N = 0 := by omega
            subst N; rfl
  | succ n ih =>
    by_cases hn : N ≤ n
    · rw [List.range_succ, sum_append, ih hn, sumOn_cons, zero n hn, sumOn_nil]
      grind
    · rw [show N = n+1 by omega]

theorem pad_sum [BEq I] [LawfulBEq I] (l : List I) (nd : l.Nodup) (h : N ≤ l.length)
    (f : Nat → K) (zero : ∀ j ≥ N, f j = 0) :
    sumOn l (fun i => f (l.idxOf i)) = sumOn (List.finRange N) (fun j => f j.val) := by
  rw [← sum_map l (fun i => l.idxOf i), positions _ nd, truncate f zero h,
    ← sum_map (List.finRange N) (fun i => i.val), fin_positions]

def padded (X : Fin N → Fin m → K) (i j : Nat) : K :=
  if hi : i < N then if hj : j < m then X ⟨i,hi⟩ ⟨j,hj⟩ else 0 else 0

def left (n b d : Nat) (X : Fin N → Fin N → K) :
    Seed.Arrays n (Fin b × Fin b) K :=
  fun p is => padded X ((blocks n b d).idxOf (readRow p, is.map Prod.fst))
    ((blocks n b d).idxOf (readCol p, is.map Prod.snd))

def right (n b k d : Nat) (Y : Fin N → Fin m → K) :
    Fin n → List (Fin b × Fin k) → K :=
  fun j js => padded Y ((blocks n b d).idxOf (j, js.map Prod.fst))
    ((digits k d).idxOf (js.map Prod.snd))

theorem left_zip (o : List (Fin b × Fin k)) (z : List (Fin b)) :
    o.zipWith (matrixTarget b k).left z = (o.map Prod.fst).zip z := by
  induction o generalizing z with
  | nil => simp
  | cons i o ih =>
    cases z <;> simp [ih] <;> rfl

theorem right_zip (o : List (Fin b × Fin k)) (z : List (Fin b)) :
    o.zipWith (matrixTarget b k).right z = z.zip (o.map Prod.snd) := by
  induction o generalizing z with
  | nil => cases z <;> simp
  | cons i o ih =>
    cases z <;> simp [ih] <;> rfl


theorem contract_entry (X : Fin N → Fin N → K) (Y : Fin N → Fin m → K)
    (i : Fin n) (row : List (Fin b)) (col : List (Fin k))
    (hr : row.length = d) (hc : col.length = d) :
    sumOn (List.finRange n) (fun j =>
      (matrixTarget b k).contract (left n b d X (flat i j)) (right n b k d Y j) (row.zip col)) =
    sumOn (blocks n b d) (fun p =>
      padded X ((blocks n b d).idxOf (i,row)) ((blocks n b d).idxOf p) *
      padded Y ((blocks n b d).idxOf p) ((digits k d).idxOf col)) := by
  have len : (row.zip col).length = d := by simp [hr,hc]
  rw [blocks, sum_flat]
  apply congrArg (sumOn _)
  funext j
  rw [sum_map, Target.contract, len]
  apply congrArg List.sum
  apply List.map_congr_left
  intro z hz
  have hl := digits_len (b := b) (d := d) hz
  simp only [left_zip, right_zip, List.map_fst_zip (show row.length ≤ col.length by omega),
    List.map_snd_zip (show col.length ≤ row.length by omega), left, right, row_flat, col_flat,
    List.map_fst_zip (show row.length ≤ z.length by omega),
    List.map_snd_zip (show z.length ≤ row.length by omega),
    List.map_fst_zip (show z.length ≤ col.length by omega),
    List.map_snd_zip (show col.length ≤ z.length by omega)]
  rfl

def multiply (X : Fin N → Fin N → K) (Y : Fin N → Fin m → K) (i : Fin N) (k : Fin m) :=
  sumOn (List.finRange N) fun j => X i j * Y j k

theorem cropped (X : Fin N → Fin N → K) (Y : Fin N → Fin m → K)
    (rows : N ≤ (blocks n b d).length) (cols : m ≤ (digits k d).length)
    (i : Fin N) (j : Fin m) :
    let p := select (blocks n b d) rows i
    let q := select (digits k d) cols j
    sumOn (List.finRange n) (fun l =>
      (matrixTarget b k).contract (left n b d X (flat p.1 l))
      (right n b k d Y l) (p.2.zip q)) = multiply X Y i j := by
  have hp := block_digits (member _ rows i)
  have hq := digits_len (member _ cols j)
  dsimp only
  rw [contract_entry X Y _ _ _ hp hq, show (blocks n b d).idxOf ((select _ rows i).1,(select _ rows i).2) = i.val from number _ (blocks_nodup ..) rows i,
    number _ (digits_nodup ..)]
  let f := fun s => padded X i.val s * padded Y s j.val
  have z : ∀ l ≥ N, f l = 0 := by
    intro l hl
    simp [f, padded, Nat.not_lt.mpr hl, Semiring.zero_mul]
  rw [pad_sum _ (blocks_nodup ..) rows f z]
  simp only [f, multiply, padded, i.isLt, j.isLt, Fin.isLt, dite_true]

def ordinary (exec : Seed.Arrays n (Fin b × Fin b) K →
      (Fin n → List (Fin b × Fin k) → K) → Fin n → List (Fin b × Fin k) → K)
    (rows : N ≤ (blocks n b d).length) (cols : m ≤ (digits k d).length)
    (X : Fin N → Fin N → K) (Y : Fin N → Fin m → K) :=
  let result := exec (left n b d X) (right n b k d Y)
  fun i j =>
    let p := select (blocks n b d) rows i
    let q := select (digits k d) cols j
    result p.1 (p.2.zip q)

theorem ordinary_correct
    (exec : Seed.Arrays n (Fin b × Fin b) K →
      (Fin n → List (Fin b × Fin k) → K) → Fin n → List (Fin b × Fin k) → K)
    (rows : N ≤ (blocks n b d).length) (cols : m ≤ (digits k d).length)
    (hex : ∀ X Y i (o : List (Fin b × Fin k)), o.length = d →
      exec X Y i o = sumOn (List.finRange n) (fun j =>
        (matrixTarget b k).contract (X (flat i j)) (Y j) o))
    (X : Fin N → Fin N → K) (Y : Fin N → Fin m → K) :
    ordinary exec rows cols X Y = multiply X Y := by
  funext i j
  have hp := block_digits (member _ rows i)
  have hq := digits_len (member _ cols j)
  unfold ordinary
  rw [hex _ _ _ _ (by simp [hp,hq])]
  exact cropped _ _ rows cols _ _

end ThinMatmul.Crop
