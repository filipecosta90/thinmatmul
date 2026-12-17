import ThinMatmul.ReaderSwapClasses

/-!
# The ordinary class and the kernel

Project along the directions by clearing their unit pivots.
The inverse operation on a complementary vector subtracts its unique
quotient lift. Both formulas work over arbitrary commutative rings.
-/

namespace ThinMatmul.ReaderSwap
open Lean.Grind
universe u
variable {K : Type u} [CommRing K] {n : Nat} {second : Bool}

def coeff : {s : Bool} → QuotientRows K s n → Exchange K s n
  | false, y => y
  | true, y => inverse y

theorem quotient_lift (hn : 0 < n) (y : QuotientRows K second n) :
    quotient (directions (coeff y)) = y := by
  cases second with
  | false => exact quotient_first hn _
  | true => exact (quotient_second hn _).trans (right_inverse y)

theorem lift_quotient (hn : 0 < n) (x : Exchange K second n) :
    coeff (quotient (directions x)) = x := by
  cases second with
  | false => exact quotient_first hn _
  | true => rw [quotient_second hn]; exact left_inverse x

theorem read_neg {a b : Nat} (x : Grid a b → K) (i j : Nat) :
    read (fun t => -x t) i j = -read x i j := by
  simp only [read]
  split <;> first | split <;> grind | grind

theorem direction_neg (x : Exchange K second n) :
    directions (fun t => -x t) = fun z k => -directions x z k := by
  funext z k
  simp only [directions,read_neg]
  grind

def Ordinary (hn : 0 < n) (x : Array K second n) := ∀ t, atPivot hn x t = 0
def Kernel (x : Array K second n) := ∀ t, quotient x t = 0

def project (hn : 0 < n) (x : Array K second n) : Array K second n :=
  fun z k => x z k - directions (atPivot hn x) z k

def restore (x : Array K second n) : Array K second n :=
  fun z k => x z k - directions (coeff (quotient x)) z k

theorem projected (hn : 0 < n) (x : Array K second n) :
    Ordinary hn (project hn x) := by
  intro t
  change atPivot hn x t - atPivot hn (directions (atPivot hn x)) t = 0
  rw [pivots]
  grind

theorem restored (hn : 0 < n) (x : Array K second n) : Kernel (restore x) := by
  intro t
  unfold restore
  rw [quotient_sub,quotient_lift hn]
  grind

theorem project_restore (hn : 0 < n) (x : Array K second n) (ok : Ordinary hn x) :
    project hn (restore x) = x := by
  have eq : atPivot hn (restore x) = fun t => -coeff (quotient x) t := by
    funext t
    change atPivot hn x t - atPivot hn (directions (coeff (quotient x))) t = _
    rw [ok,pivots]
    grind
  unfold project
  rw [eq,direction_neg]
  unfold restore
  funext z k
  grind

theorem restore_project (hn : 0 < n) (x : Array K second n) (ok : Kernel x) :
    restore (project hn x) = x := by
  have eq : quotient (project hn x) =
      quotient (directions (fun t => -atPivot hn x t)) := by
    have lift : quotient (directions (fun t => -atPivot hn x t)) =
        fun t => -quotient (directions (atPivot hn x)) t := by
      have van := quotient_sub x x
      have zero : (fun z k => x z k - x z k) = (fun _ _ => (0 : K)) := by
        funext z k; grind
      rw [zero] at van
      rw [direction_neg,show (fun z k => -directions (atPivot hn x) z k) =
          (fun z k => (0 : K) - directions (atPivot hn x) z k) by funext z k; grind,
        quotient_sub,van]
      funext t
      grind
    unfold project
    rw [quotient_sub,lift]
    funext t
    rw [ok]
    grind
  unfold restore
  rw [eq,lift_quotient hn,direction_neg]
  unfold project
  funext z k
  grind

/-- Block coordinates in the basis with ordinary vectors first. -/
def unpack (hn : 0 < n) (x : Array K second n) :=
  (project hn x,atPivot hn x)

def pack (x : Array K second n) (g : Exchange K second n) : Array K second n :=
  fun z k => x z k + directions g z k

theorem pack_unpack (hn : 0 < n) (x : Array K second n) :
    pack (unpack hn x).1 (unpack hn x).2 = x := by
  funext z k
  simp only [unpack,pack,project]
  grind

theorem unpack_pack (hn : 0 < n) (x : Array K second n) (g : Exchange K second n)
    (ok : Ordinary hn x) : unpack hn (pack x g) = (x,g) := by
  have e : atPivot hn (pack x g) = g := by
    funext t
    change atPivot hn x t + atPivot hn (directions g) t = _
    rw [ok,pivots]
    grind
  unfold unpack project
  rw [e]
  refine Prod.ext ?_ rfl
  funext z k
  simp only [pack]
  grind

end ThinMatmul.ReaderSwap
