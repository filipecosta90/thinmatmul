import RamCollapse

/-! Group the contraction index of an M by P by k product. One larger
tuple product is followed by a sum over lanes. The slot in the same
row of the second matrix always uses the identical lane. -/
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
open Copies (major minor combine join_split)
variable {d e f : ℕ}

namespace Last


theorem contract (hg : 0 < g) (μ : A →+ A →+ A)
    (x : Grid d e → A) (y : Grid e f → A) (o : Grid d f) :
    (∑ i, matrix (bi (together g μ)) (adjacent g x) (gather g y) o i) =
    matrix (bi μ) x y o := by
  let u := fun j : Fin (blocks e g) =>
    (bi (together g μ)).apply (adjacent g x (o.1,j)) (gather g y (j,o.2))
  have eval (i : Fin g) :
      ((List.finRange (blocks e g)).map u).sum i =
      ∑ j : Fin (blocks e g), u j i := by
    let ev := Pi.evalAddMonoidHom (fun _ : Fin g => A) i
    change ev ((List.finRange _).map u).sum = _
    rw [← List.sum_map_hom]
    simp [List.finRange,Function.comp_def,List.sum_ofFn,ev]
  let z := fun j : Fin e => μ (x (o.1,j)) (y (j,o.2))
  let pad := fun j => if h : j < e then z ⟨j,h⟩ else 0
  have eq (j : Fin (blocks e g)) (i : Fin g) : u j i = pad (j.val*g+i.val) := by
    change μ (adjacent g x (o.1,j) i) (gather g y (j,o.2) i) = _
    unfold adjacent gather pad z
    split <;> simp
  have zz := (Panel.total_fin (blocks e g) (fun i =>
    Panel.total (List.finRange g) (fun j => pad (i*g+j.val)))).trans
      ((Panel.total_blocks (blocks e g) g pad).trans
        (Panel.total_pad (blocks_bounds e hg).1 z))
  change (∑ i : Fin g, ((List.finRange _).map u).sum i) = _
  simp only [eval]
  rw [Finset.sum_comm]
  refine Eq.trans ?_ zz
  simp only [Panel.total,List.finRange,List.map_ofFn,List.sum_ofFn,Function.comp_def,eq]

def productPlan (F : Program) (u : Chip C) (W h g d₀ s a b c t d e f : ℕ)
    (T X Y : List ℕ) :=
  let P := expand d₀ s g T
  let R := u.init.setup W h P
  let xx := packInput W u R 1 (align s g d e X)
  let yy := packInput W u R 1 (collect s g e f (singles s g (e*f) Y))
  let zz := F.adapt u W R a c b t d (blocks e g) f xx yy
  flattenOutput s g (d*f) (zz.map (collapse u W R s g))

theorem prepare_tuple (D : Instance (layout l g)) (good : p.Correct W h (layout l g))
    (x : Grid d e → Fin g → A) :
    packInput W p (p.init.setup W h D.input) 1 (compact (layout l g) x) =
      encoded (layout l g) x := by
  unfold packInput compact encoded addresses
  rw [← row_apply,List.map_map]
  exact List.map_congr_left fun _ _ => by simp only [Function.comp_apply,one_mul];exact (good D).1 _

theorem contraction_correct (D : Instance l) (good : p.Correct W h (layout l g))
    (hs : 0 < lengthBits 0 l) (hg : 0 < g)
    (ha : 0 < a) (hb : 0 < b) (Q : MM a c b) (ok : Q.Correct) (t : ℕ)
    (rows : d ≤ a^t) (inner : blocks e g ≤ c^t) (cols : f ≤ b^t)
    (x : Grid d e → A) (y : Grid e f → A) :
    productPlan (machine Q) p W h g l.length (lengthBits 0 l) a b c t d e f
      D.input (binary l g x) (binary l g y) =
    binary l g (matrix (bi D.op) x y) := by
  let R := p.init.setup W h (D.wide g).input
  rw [productPlan,singles_eq hs hg,collect_ok,align_eq hs hg,grouped]
  rw [show p.init.setup W h (expand l.length (lengthBits 0 l) g D.input) = R from rfl]
  rw [prepare_tuple (D.wide g) good,prepare_tuple (D.wide g) good,
    adapt_correct (D.wide g) good ha hb Q ok t rows inner cols _ _]
  rw [← flatten_correct]
  apply congrArg (flattenOutput _ _ _)
  unfold encoded addresses compact
  rw [← row_apply,List.map_map]
  apply List.map_congr_left
  intro o _
  rw [Function.comp_apply,collapse_ok hg (D.wide g) good]
  exact congrArg (fun z => load 0 z l) (contract hg D.op x y o)

end Last
end
end ThinMatmul.WordRAM
