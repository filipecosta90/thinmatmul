import RationalStopFinal

/-! Materialize the fixed integer data as finite lists. A separate
evaluation at each tensor exponent needs no call to a score function.
The same finite tables work for all exponents. -/
set_option autoImplicit false
namespace ThinMatmul.RationalStop.Integer
open WindowPower StoppedList BudgetTransfer
variable {S : Type} [DecidableEq S]

structure Alphabet (S : Type) where
  offset : ℤ
  letters : List (S × ℤ)

def pack (s : Schedule S) (a : Axis S) : Alphabet S :=
  ⟨a.offset,s.entries.map fun i => (i,a.step i)⟩

def unpack (l : Alphabet S) : Axis S :=
  ⟨fun i => ScanCircuit.lookup i 0 l.letters,l.offset⟩

theorem unpack_pack (s : Schedule S) (a : Axis S) : unpack (pack s a) = a := by
  have e : (unpack (pack s a)).step = a.step :=
    funext fun i => ScanCircuit.lookup_map _ a.step _ (s.covers i)
  exact congrArg (fun f => Axis.mk f a.offset) e

structure Fixed (S : Type) where
  lo : ℕ
  hi : ℕ
  yes : Alphabet S
  no : Alphabet S

def encode (s : Schedule S) (a : Panel S) : Fixed S :=
  ⟨a.lo,a.hi,pack s (a.scores true),pack s (a.scores false)⟩

def decode (l : Fixed S) : Panel S :=
  ⟨l.lo,l.hi,fun b => if b then unpack l.yes else unpack l.no⟩

theorem decode_encode (s : Schedule S) (a : Panel S) : decode (encode s a) = a := by
  have e : (decode (encode s a)).scores = a.scores := by
    funext v
    cases v <;> exact unpack_pack _ _
  exact congrArg (fun f => Panel.mk a.lo a.hi f) e

def fixedTable (s : Schedule S) (γ : ℚ) (n : ℕ) (bs : List (Band S ℚ)) :=
  (bs.map (panel s γ n)).map (encode s)

def compute (s : Schedule S) (t : ℕ) (ls : List (Fixed S)) :=
  book s t (ls.map decode)

theorem compute_eq (s : Schedule S) (t : ℕ) (γ : ℚ) (n : ℕ) (bs : List (Band S ℚ)) :
    compute s t (fixedTable s γ n bs) = records s t γ n bs := by
  simp only [compute,fixedTable,records,List.map_map,Function.comp_def,decode_encode]

omit [DecidableEq S] in
theorem size (s : Schedule S) (γ : ℚ) (n : ℕ) (bs : List (Band S ℚ)) :
    ((fixedTable s γ n bs).map (fun a => a.yes.letters.length + a.no.letters.length)).sum =
      bs.length * (2*s.size) := by
  simp only [fixedTable,List.map_map,Function.comp_def,encode,pack,List.length_map,
    List.map_const',Schedule.size,List.sum_replicate_nat,two_mul]

theorem hardwire {I x y k n d C m W : ℕ} {pad : ℝ} (a : Seed n d I x y k C m W pad)
    (large : 2 ≤ a.layout.slots.size) :
    ∃ ls : List (Fixed a.S), ∃ c : ℕ,
    ∀ (t : ℕ) (dummy : Input (I^t) (x^t) (y^t)),
    let fs := IntegralLayers.cleared a.X
    let s := a.layout.slots
    let T := compute s t ls
    ∃ h : Good s t T,
    let D := materialize a.layout fs (a.wiring t dummy) T h
    let A := data a.layout fs a.bands (a.wiring t dummy) n (Stage.rate n d)
    D = A ∧
    (expanded D fs.length).flatMap Prod.fst = A.wires fs.length ∧
    ((T.map fun p => ops p.yes + ops p.no).sum + cacheReads s t T) +
      ((expanded D fs.length).map Prod.snd).sum * lookupCost T ≤
      c * (a.r^t+1)*(s.size^t)^(a.P*fs.length+4) := by
  obtain ⟨bs,_,h⟩ := actual a large
  refine ⟨fixedTable a.layout.slots ((d:ℚ)/(n:ℚ)^2) n bs,
    constant bs (IntegralLayers.cleared a.X).length,?_⟩
  intro t dummy
  simp only [compute_eq]
  exact ⟨good ..,h t dummy⟩

end ThinMatmul.RationalStop.Integer
