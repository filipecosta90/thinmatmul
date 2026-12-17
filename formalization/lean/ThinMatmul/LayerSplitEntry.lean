import ThinMatmul.LayerSplit

/-!
# Reader coefficients in the two-block basis

The first three labels address disjoint pieces of the ordinary block.
The fourth addresses the quotient. On the output side the inverse
transpose first removes the lift of the quotient before reading the
ordinary coefficients.
-/
namespace ThinMatmul.Layer.Split
open Lean.Grind ThinMatmul.BatchRestriction ThinMatmul.Interpolate
universe u
variable {K : Type u} [Field K] {p b c r n a : Nat}

def loc (l : Fin 4) (x : Local p) (ok : x.2 < if l = 3 then c else b) : Index p b c :=
  if h : l = 0 then .inl (x.1,⟨x.2,by simp [h] at ok; exact ok⟩)
  else if h : l = 1 then .inr (.inl ⟨x.2,by simp [h] at ok; exact ok⟩)
  else if h : l = 2 then .inr (.inr (.inl ⟨x.2,by simp [h] at ok; exact ok⟩))
  else .inr (.inr (.inr ⟨x.2,by simp [show l = 3 by omega] at ok; exact ok⟩))

theorem branch_loc (l : Fin 4) (x : Local p) (ok : x.2 < if l = 3 then c else b) :
    branch (loc l x ok) = l := by
  rcases four_cases l with rfl|rfl|rfl|rfl <;> rfl

theorem local_loc (hp : 0 < p) (l : Fin 4) (x : Local p) (ok : x.2 < if l = 3 then c else b)
    (head : l ≠ 0 → x.1.val = 0) :
    localIndex hp (loc l x ok) = x := by
  rcases four_cases l with rfl|rfl|rfl|rfl
  · rfl
  all_goals exact Prod.ext (Fin.ext (head (by decide)).symm) rfl

omit [Field K] in
theorem read_loc (l : Fin 4) (x : Local p) (ok : x.2 < if l = 3 then c else b)
    (v : PolynomialSplit.Blocks K p) :
    choose v (loc l x ok) = Interpolate.read l x v := by
  rcases four_cases l with rfl|rfl|rfl|rfl <;> rfl

theorem choose_source (l : Fin 4) (x : Local p) (ok : x.2 < if l = 3 then c else b) :
    choose (Interpolate.source (K := K) l x) = delta (loc l x ok) := by
  funext i
  rcases four_cases l with rfl|rfl|rfl|rfl <;>
    rcases i with i|i|i|i <;>
    simp [loc,choose,Interpolate.source,unitPoly,delta,Prod.ext_iff] <;> simp only [Fin.ext_iff]
  all_goals split <;> simp_all [unitPoly]

theorem read_delta {I : Type} [DecidableEq I] (f : Numbering I n) (i : I) :
    delta (K := K) (f.idx i) ∘ f.idx = delta i := by
  funext j
  simp [Function.comp_apply,delta,show f.idx j = f.idx i ↔ j = i from
    ⟨fun h => f.injected h,fun h => congrArg f.idx h⟩]

theorem impulse_delta (i : Cell p n) :
    rows (delta i) = impulse (K := K) i := by
  funext j k
  by_cases h : k < n
  · simp [rows,extend,delta,impulse,h,Prod.ext_iff,Fin.ext_iff,eq_comm]
  · simp [rows,extend,impulse,h,show i.2.val ≠ k by have := i.2.isLt; omega]

variable (hp : 0 < p) (size : (p+1)*r = b+c+a)

def inputBasis : Power.Square K (degree p b r) :=
  square (c := c+a) (by omega) hp

def outputBasis : Power.Square K (degree p (b+a) r) :=
  Power.dual (square (c := c) (by omega) hp)

def inputIndex (l : Fin 4) (x : Local p) (ok : x.2 < sourceLength a b c l) :
    Fin (degree p b r) :=
  (number (c := c+a) (by omega)).idx (loc l x ok)

def outputIndex (l : Fin 4) (x : Local p) (ok : x.2 < targetLength a b c l) :
    Fin (degree p (b+a) r) :=
  (number (c := c) (by omega)).idx (loc l x ok)

def oldIn (i : Cell p (b+r)) := (Numbering.pair _ _).idx i

def oldOut (i : Cell p (b+r+a)) :=
  (Numbering.pair (p+1) (b+a+r)).idx (i.1,Fin.cast (Nat.add_right_comm b r a) i.2)

theorem input_entry (l : Fin 4) (x : Local p) (ok : x.2 < sourceLength a b c l)
    (i : Cell p (b+r)) :
    (inputBasis hp size).mat (oldIn i) (inputIndex size l x ok) =
      inputMap (K := K) a b c r l x i := by
  unfold sourceLength at ok
  change encodeVec (c := c+a) (by omega) (delta (inputIndex size l x ok)) (oldIn i) = _
  rw [encodeVec]
  unfold inputIndex
  rw [read_delta,← choose_source (c := c+a) l x ok,refill (source_valid l x ok)]
  rw [source_binary (a := a) (c := c)]
  simp only [oldIn,Function.comp_apply,Numbering.read]
  rfl

theorem output_entry (l : Fin 4) (x : Local p) (ok : x.2 < targetLength a b c l)
    (i : Cell p (b+r+a)) :
    (outputBasis hp size).mat (oldOut i) (outputIndex size l x ok) =
      outputMap (K := K) a b c r l x i := by
  unfold targetLength at ok
  change decodeVec (c := c) (by omega) (delta (oldOut i)) (outputIndex size l x ok) = _
  rw [decodeVec,oldOut,read_delta,impulse_delta]
  unfold outputIndex
  simp only [Function.comp_apply,Numbering.read]
  rw [read_loc]
  exact read_binary l x _

end ThinMatmul.Layer.Split
