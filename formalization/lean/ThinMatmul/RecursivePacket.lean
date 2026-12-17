import ThinMatmul.PacketExpansion

/-!
# The recursive erasure code of Lemma A.2

An element of `Code w` stores the actual finite graphs and the two layer
certificates needed at each doubling. Output coordinates are in row order
in `Fin (4*w)`, so the sampler can act on them without reindexing.
A separate `Plan w` stores the chosen repair schedules. The same plan works
for all data over every abelian group, with arbitrary values in erased cells.
-/

namespace ThinMatmul.RecursivePacket
open Lean.Grind ThinMatmul.PacketPeeling

universe u
variable {n w : Nat} {K : Type u}

def first (i : Fin (2*n)) : Fin (4*(2*n)) := ⟨i.val, by omega⟩
def middle (i : Fin (4*n)) : Fin (4*(2*n)) := ⟨2*n + i.val, by omega⟩
def last (i : Fin (2*n)) : Fin (4*(2*n)) := ⟨6*n + i.val, by omega⟩

def stitch (x : Fin (2*n) → K) (y : Fin (4*n) → K) (z : Fin (2*n) → K)
    (i : Fin (4*(2*n))) : K :=
  if h : i.val < 2*n then x ⟨i.val,h⟩
  else if _ : i.val < 6*n then y ⟨i.val - 2*n, by omega⟩
  else z ⟨i.val - 6*n, by omega⟩

section Layout
variable (x : Fin (2*n) → K) (y : Fin (4*n) → K) (z : Fin (2*n) → K)

@[simp] theorem stitch_first (i : Fin (2*n)) : stitch x y z (first i) = x i := by
  simp [stitch, first, i.isLt]

@[simp] theorem stitch_middle (i : Fin (4*n)) : stitch x y z (middle i) = y i := by
  simp [stitch, middle, show 2*n+i.val < 6*n by omega, show ¬2*n+i.val < 2*n by omega]

@[simp] theorem stitch_last (i : Fin (2*n)) : stitch x y z (last i) = z i := by
  simp [stitch, last, show ¬6*n+i.val < 2*n by omega, show ¬6*n+i.val < 6*n by omega]

theorem layout (n : Nat) :
    List.finRange (4*(2*n)) =
      (List.finRange (2*n)).map first ++
      (List.finRange (4*n)).map middle ++
      (List.finRange (2*n)).map last := by
  apply List.ext_getElem
  · simp; omega
  intro i hi _
  apply Fin.ext
  by_cases h : i < 6*n
  · rw [List.getElem_append_left (by simp; omega)]
    by_cases h' : i < 2*n
    · rw [List.getElem_append_left (by simp; omega)]
      simp [first]
    · rw [List.getElem_append_right (by simp; omega)]
      simp [middle]; omega
  · rw [List.getElem_append_right (by simp; omega)]
    simp [last]; omega

theorem lost_count (lost : Fin (4*(2*n)) → Bool) :
    (List.finRange (4*(2*n))).countP lost =
      (List.finRange (2*n)).countP (lost ∘ first) +
      (List.finRange (4*n)).countP (lost ∘ middle) +
      (List.finRange (2*n)).countP (lost ∘ last) := by
  rw [layout]
  simp only [List.countP_append, List.countP_map]

theorem filter_sublist {I : Type} [DecidableEq I] {s l : List I}
    (h : s.Sublist l) (hd : l.Nodup) :
    l.filter (fun i => decide (i ∈ s)) = s := by
  induction h with
  | slnil => rfl
  | @cons s l a sub ih =>
    have ha := List.nodup_cons.mp hd
    have hi : a ∉ s := fun h => ha.1 (sub.subset h)
    simp [hi, ih ha.2]
  | @cons_cons s l a _ ih =>
    have ha := List.nodup_cons.mp hd
    have eq : l.filter (fun i => decide (i ∈ a :: s)) =
        l.filter (fun i => decide (i ∈ s)) := by
      refine List.filter_congr ?_
      intro i hi
      have ne : i ≠ a := by intro h; subst i; exact ha.1 hi
      simp [ne]
    rw [List.filter_cons, eq, ih ha.2]
    simp

theorem count_sublist {s : List (Fin n)} (h : s.Sublist (List.finRange n)) :
    (List.finRange n).countP (fun i => decide (i ∈ s)) = s.length := by
  rw [List.countP_eq_length_filter, filter_sublist h (List.nodup_finRange _)]

end Layout

/-- The two halves of the graph data are A_(2n) on x and A_(4n) on y.
    Layer counts edges with multiplicity, even for repeated summands. -/
inductive Code : Nat → Type
  | one : Code 1
  | join {n : Nat} (inner : Code n)
      (A : Fin n → List (Fin (2*n))) (B : Fin (2*n) → List (Fin (4*n)))
      (ha : Layer A (List.finRange n) (2*n))
      (hb : Layer B (List.finRange (2*n)) (2*(2*n))) : Code (2*n)

def checkSum {I C : Type} [AddCommGroup K] (A : C → List I) (x : I → K) :=
  fun c => ((A c).map x).sum

def Code.encode [AddCommGroup K] : {n : Nat} → Code n → (Fin n → K) → Fin (4*n) → K
  | _, .one, x => fun _ => x 0
  | _, .join inner A B _ _, x =>
    let y := inner.encode (checkSum A x)
    stitch x y (checkSum B y)

def Code.additions : {n : Nat} → Code n → Nat
  | _, .one => 0
  | _, @Code.join n inner A B _ _ =>
    ((List.finRange n).map fun c => (A c).length).sum + inner.additions +
    ((List.finRange (2*n)).map fun c => (B c).length).sum

theorem Code.additions_le (c : Code w) : c.additions ≤ 96*w := by
  induction c with
  | one => decide
  | join inner A B ha hb ih =>
    unfold additions
    have a := ha.edges
    have b := hb.edges
    omega

inductive Plan : Nat → Type
  | one : Plan 1
  | join {n : Nat}
      (recoverY : List (Repair (Fin (4*n)) (Fin (2*n))))
      (inner : Plan n)
      (recoverX : List (Repair (Fin (2*n)) (Fin n))) : Plan (2*n)

def Plan.cost : {n : Nat} → Plan n → Nat
  | _, .one => 0
  | _, .join y inner x => work y + inner.cost + work x

def Plan.eval [AddCommGroup K] : {n : Nat} → Plan n → (Fin (4*n) → K) → Fin n → K
  | _, .one, v => fun _ => v 0
  | _, .join repairY inner repairX, v =>
    let y := run (v ∘ last) repairY (v ∘ middle)
    let z := inner.eval y
    run z repairX (v ∘ first)

/-- Repair schedules are fixed before the abelian group and its inputs. -/
theorem Code.correct (c : Code w) (lost : Fin (4*w) → Bool)
    (few : 384 * (List.finRange (4*w)).countP lost < w) :
    ∃ p : Plan w, p.cost ≤ 96*w ∧
    ∀ {K : Type u} [AddCommGroup K] (x : Fin w → K) (v : Fin (4*w) → K),
      (∀ i, lost i = false → v i = c.encode x i) → p.eval v = x := by
  induction c with
  | one =>
    refine ⟨.one, by decide, ?_⟩
    intro K _ x v ok
    have clean := List.countP_eq_zero.mp (show (List.finRange (4*1)).countP lost = 0 by omega)
    funext i
    have e : i = 0 := Fin.ext (by omega)
    subst i
    exact ok 0 (by simpa using clean 0 (List.mem_finRange _))
  | @join n inner A B ha hb ih =>
    rw [lost_count] at few
    have sy : ((List.finRange (4*n)).filter (lost ∘ middle)).Sublist
        (List.finRange (4*n)) := List.filter_sublist
    have sx : ((List.finRange (2*n)).filter (lost ∘ first)).Sublist
        (List.finRange (2*n)) := List.filter_sublist
    obtain ⟨t, py, ht, nt, cy, okY⟩ :=
      peel_y B _ (lost ∘ last) hb (sy.nodup (List.nodup_finRange _))
        (by rw [← List.countP_eq_length_filter]; omega)
    obtain ⟨px, cx, okX⟩ :=
      peel_x A _ ha (sx.nodup (List.nodup_finRange _))
        (by rw [← List.countP_eq_length_filter]; omega)
    obtain ⟨p, cp, ok⟩ := ih (fun i => decide (i ∈ t))
      (by rw [count_sublist (ht.trans sy)]; omega)
    refine ⟨.join py p px, by unfold Plan.cost; omega, ?_⟩
    intro K _ x v given
    simp only [encode] at given
    let y := inner.encode (checkSum A x)
    have knownY : ∀ i, i ∉ (List.finRange (4*n)).filter (lost ∘ middle) →
        (v ∘ middle) i = y i := by
      intro i hi
      have h : lost (middle i) = false := by simpa using hi
      simpa [y] using given (middle i) h
    have knownZ : ∀ i ∈ List.finRange (2*n), (lost ∘ last) i = false →
        (v ∘ last) i = ((B i).map y).sum := by
      intro i _ h
      simpa [checkSum,y] using given (last i) h
    have recY := run_correct B _ _ okY y (v ∘ last) knownZ _ knownY
    have recZ := ok (checkSum A x) _ (fun i hi => recY i (by simpa using hi))
    have knownX : ∀ i, i ∉ (List.finRange (2*n)).filter (lost ∘ first) →
        (v ∘ first) i = x i := by
      intro i hi
      have h : lost (first i) = false := by simpa using hi
      simpa using given (first i) h
    rw [Plan.eval]
    rw [recZ]
    funext i
    exact run_correct A _ _ okX x (checkSum A x) (fun _ _ _ => rfl) _ knownX i (by simp)

/-- Construct a complete code for every dyadic width once the finite graph
existence assertion is available. -/
theorem code_exists (graphs : ∀ n : Nat, 0 < n →
    ∃ A : Fin n → List (Fin (2*n)), Layer A (List.finRange n) (2*n))
    (m : Nat) : Nonempty (Code (2^m)) := by
  induction m with
  | zero => exact ⟨.one⟩
  | succ m ih =>
    rw [Nat.pow_succ, Nat.mul_comm]
    obtain ⟨c⟩ := ih
    obtain ⟨A, ha⟩ := graphs (2^m) (Nat.pow_pos (by decide))
    obtain ⟨B, hb⟩ := graphs (2*(2^m)) (Nat.mul_pos (by decide) (Nat.pow_pos (by decide)))
    have eq : 2*(2*(2^m)) = 4*(2^m) := by omega
    have aux : ∃ T : Fin (2*(2^m)) → List (Fin (4*(2^m))),
        Layer T (List.finRange (2*(2^m))) (2*(2*(2^m))) := by
      rw [← eq]
      exact ⟨B, hb⟩
    obtain ⟨T, ht⟩ := aux
    exact ⟨.join c A T ha ht⟩

end ThinMatmul.RecursivePacket
