import ThinMatmul.ReaderSwapSplit

/-!
# Triangular split and its inverse transpose

In child coordinates the ordinary block carries polynomials of length
n and the exchanged block carries the quotient. In parent coordinates
the first component has zero unit pivots and the second component is
a full set of direction coefficients. Both directions of the basis
change are lower triangular. Pulling a functional back by the inverse
therefore gives the upper triangular change on the output.
-/

namespace ThinMatmul.ReaderSwap
open Lean.Grind ThinMatmul.PolynomialSplit
universe u
variable {K : Type u} [CommRing K] {n : Nat} {second : Bool}

theorem read_add {a b : Nat} (x y : Grid a b → K) (i j : Nat) :
    read (fun t => x t + y t) i j = read x i j + read y i j := by
  simp only [read]
  split <;> first | split <;> grind | grind

theorem direction_add (x y : Exchange K second n) :
    directions (fun t => x t + y t) =
    fun z k => directions x z k + directions y z k := by
  funext z k
  simp only [directions,read_add]
  grind

theorem quotient_add (x y : Array K second n) :
    quotient (fun z k => x z k + y z k) = fun t => quotient x t + quotient y t := by
  funext t
  rw [quotient,quotient,quotient,← Panel.total_add]
  apply Panel.total_congr
  intro j _
  unfold shifted
  split <;> first | split <;> grind | grind

theorem quotient_pack (x : Array K second n) (g : Exchange K second n) :
    quotient (pack x g) = fun t => quotient x t + quotient (directions g) t :=
  quotient_add _ _

theorem project_pack (hn : 0 < n) (x : Array K second n) (g : Exchange K second n) :
    project hn (pack x g) = project hn x := by
  have h : atPivot hn (pack x g) = fun t => atPivot hn x t + g t := by
    funext t
    change atPivot hn x t + atPivot hn (directions g) t = _
    rw [pivots]
  unfold project
  rw [h,direction_add]
  funext z k
  simp only [pack]
  grind

abbrev OrdIn (K : Type u) [CommRing K] (second : Bool) (n : Nat) :=
  {f : Children K second n // Valid f}

abbrev OrdOut (K : Type u) [CommRing K] (second : Bool) {n : Nat} (hn : 0 < n) :=
  {x : Array K second n // Ordinary hn x}

abbrev Child (K : Type u) [CommRing K] (second : Bool) (n : Nat) :=
  OrdIn K second n × QuotientRows K second n

abbrev Parent (K : Type u) [CommRing K] (second : Bool) {n : Nat} (hn : 0 < n) :=
  OrdOut K second hn × Exchange K second n

def firstDiag (hn : 0 < n) (f : OrdIn K second n) : OrdOut K second hn :=
  ⟨project hn (synthesis f.val),projected hn _⟩

/-- Recover a valid child by the polynomial backward substitution.
    All divisions are by unit pivots. -/
def peel {m : Nat} (x : Rows K m) : Rows K (m+1) :=
  BinarySplit.backwards 1 m x
    (fun k => -Panel.total (List.finRange m) fun j => shift j.val (x j) (m+k))

theorem peel_U {m : Nat} (h : n < m) {f : Rows K (m+1)} (hf : Fits n f) :
    peel (BinarySplit.U 1 f) = f := by
  cases m with
  | zero => omega
  | succ m =>
    let x := BinarySplit.U 1 f
    have e : (fun k => -Panel.total (List.finRange (m+1))
        (fun j => shift j.val (x j) (m+1+k))) =
        -(drop ((m+1)*1) (combine 1 m x)) := by
      funext k
      simp only [neg_at,drop,Nat.mul_one,horner]
    change peel x = _
    unfold peel
    rw [e]
    exact BinarySplit.pull_U (by omega) hf

def decode (x : Array K second n) : Children K second n :=
  fun i => peel (row (restore x) i)

theorem decode_diag (hn : 0 < n) (f : OrdIn K second n) :
    decode (firstDiag hn f).val = f.val := by
  change (fun i => peel (row (restore (project hn (synthesis f.val))) i)) = _
  rw [restore_project hn _ (synthesis_kernel hn f.val f.property)]
  funext i
  rw [row_synthesis f.val f.property,peel_U (apart hn) (f.property i)]

theorem decode_valid (hn : 0 < n) (x : OrdOut K second hn) :
    Valid (decode x.val) := by
  obtain ⟨f,hf,e,_⟩ := ordinary_diagonal hn x.val x.property
  have h := decode_diag hn (⟨f,hf⟩ : OrdIn K second n)
  change decode (project hn (synthesis f)) = f at h
  rw [e] at h
  rw [h]
  exact hf

def firstInv (hn : 0 < n) (x : OrdOut K second hn) : OrdIn K second n :=
  ⟨decode x.val,decode_valid hn x⟩

theorem first_left (hn : 0 < n) (f : OrdIn K second n) :
    firstInv hn (firstDiag hn f) = f := Subtype.ext (decode_diag hn f)

theorem first_right (hn : 0 < n) (x : OrdOut K second hn) :
    firstDiag hn (firstInv hn x) = x := by
  obtain ⟨f,hf,e,_⟩ := ordinary_diagonal hn x.val x.property
  have eq : firstDiag hn (⟨f,hf⟩ : OrdIn K second n) = x := Subtype.ext e
  rw [← eq,first_left]

/-- Lower triangular matrix, with first diagonal the ordinary projection
    and second diagonal the inverse of the direction quotient. -/
def lower (hn : 0 < n) (x : Child K second n) : Parent K second hn :=
  (firstDiag hn x.1,fun t => atPivot hn (synthesis x.1.val) t + coeff x.2 t)

def lowerInv (hn : 0 < n) (z : Parent K second hn) : Child K second n :=
  (firstInv hn z.1,quotient (pack z.1.val z.2))

theorem invert_left (hn : 0 < n) (x : Child K second n) :
    lowerInv hn (lower hn x) = x := by
  let v := synthesis x.1.val
  have h : pack (project hn v) (fun t => atPivot hn v t + coeff x.2 t) =
      pack v (coeff x.2) := by
    unfold pack
    rw [direction_add]
    funext z k
    simp only [project]
    grind
  refine Prod.ext (first_left hn x.1) ?_
  change quotient (pack (project hn v) (fun t => atPivot hn v t + coeff x.2 t)) = x.2
  rw [h,quotient_pack,quotient_lift hn]
  funext t
  have ker : quotient v t = 0 := synthesis_kernel hn _ x.1.property t
  rw [ker]
  grind

theorem invert_right (hn : 0 < n) (z : Parent K second hn) :
    lower hn (lowerInv hn z) = z := by
  have a : synthesis (firstInv hn z.1).val = restore z.1.val := by
    have e := congrArg Subtype.val (first_right hn z.1)
    change project hn (synthesis (firstInv hn z.1).val) = _ at e
    exact (restore_project hn _ (synthesis_kernel hn _ (firstInv hn z.1).property)).symm.trans
      (congrArg restore e)
  have b : quotient (pack z.1.val z.2) =
      quotient (directions (fun t => coeff (quotient z.1.val) t + z.2 t)) := by
    rw [quotient_pack,direction_add,quotient_add,quotient_lift hn]
  refine Prod.ext (first_right hn z.1) ?_
  change (fun t => atPivot hn (synthesis (firstInv hn z.1).val) t +
    coeff (quotient (pack z.1.val z.2)) t) = z.2
  rw [a,b,lift_quotient hn]
  funext t
  change (atPivot hn z.1.val t - atPivot hn (directions (coeff (quotient z.1.val))) t) +
    (coeff (quotient z.1.val) t + z.2 t) = _
  rw [z.1.property,pivots]
  grind

theorem lower_realizes (hn : 0 < n) (x : Child K second n) :
    pack (lower hn x).1.val (lower hn x).2 = pack (synthesis x.1.val) (coeff x.2) := by
  unfold lower firstDiag pack
  simp only [direction_add,project]
  funext z k
  grind

/-- Composition of a linear functional with the inverse is the action
    of the inverse transpose. Its evaluation identity holds for arbitrary
    functions, hence also for each linear functional. -/
def inverseTranspose (hn : 0 < n) (y : Child K second n → K)
    (z : Parent K second hn) : K := y (lowerInv hn z)

theorem adjoint (hn : 0 < n) (x : Child K second n) (y : Child K second n → K) :
    inverseTranspose hn y (lower hn x) = y x := by
  rw [inverseTranspose,invert_left]

theorem upper (hn : 0 < n) (f : OrdIn K second n → K)
    (g : QuotientRows K second n → K)
    (hg : ∀ x y, g (fun t => x t + y t) = g x + g y)
    (z : Parent K second hn) :
    inverseTranspose hn (fun x => f x.1 + g x.2) z =
    (f (firstInv hn z.1) + g (quotient z.1.val)) + g (quotient (directions z.2)) := by
  simp only [inverseTranspose,lowerInv,quotient_pack,hg]
  grind

end ThinMatmul.ReaderSwap
