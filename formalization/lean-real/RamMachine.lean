import RamStraight

/-! Execute on compact scalar left entries and adjacent compact groups
on the right. The output includes zeroes in every unused final lane. -/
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

def row (a b : ℕ) := (Schedule.fin a).pair (Schedule.fin b)

theorem row_apply (f : Grid a b → B) :
    (row a b).entries.map f = rowOrder f := by
  simp [row,Schedule.fin,Schedule.pair,List.finRange,List.flatMap_def,
    rowOrder,PackedRam.concatenate,List.map_flatten,Function.comp_def]

def compact (l : List (Digit A)) (x : Grid a b → A) :=
  rowOrder fun i => load 0 (x i) l

def grouped (l : List (Digit A)) (g : ℕ) (x : Grid a b → A) :=
  compact (layout l g) (adjacent g x)

def machine (Q : MM a b c) :=
  lower (row a b) (row b c) (row a c) Q

def packInput (W : ℕ) (p : Chip C) (r : ROM) (k : ℕ) (X : List ℕ) :=
  X.map (fun z => p.pad.eval W r (k*z) 0)

def Program.solve (F : Program) (p : Chip C) (W h g d s : ℕ) (T X Y : List ℕ) :=
  let P := expand d s g T
  let r := p.init.setup W h P
  let x := packInput W p r (repeatMask s g) X
  let y := packInput W p r 1 Y
  (F.run p W h P x y).map (fun z => p.remove.eval W r z 0)

theorem lane_result (Q : MM a b (blocks c g)) (ok : Q.Correct) (μ : A →+ A →+ A)
    (x : Grid a b → A) (y : Grid b c → A) :
    Q.eval (bi (together g μ)) (left g x) (adjacent g y) =
      adjacent g (matrix (bi μ) x y) := by
  funext o j
  rw [Bilinear.universal ok]
  let r := Pi.evalAddMonoidHom (fun _ : Fin g => A) j
  let v := fun k : Fin b =>
    (bi (together g μ)).apply (left g x (o.1,k)) (adjacent g y (k,o.2))
  change r ((List.finRange b).map v).sum = _
  rw [← List.sum_map_hom]
  change ((List.finRange b).map (fun k => μ (x (o.1,k)) (adjacent g y (k,o.2) j))).sum = _
  by_cases hit : o.2.val*g+j.val < c
  · simp only [adjacent,hit,↓reduceDIte];rfl
  · simp [adjacent,hit]

theorem solve_correct (D : Instance l) (good : p.Correct W h (layout l g))
    (Q : MM a b (blocks c g)) (ok : Q.Correct)
    (x : Grid a b → A) (y : Grid b c → A) :
    (machine Q).solve p W h g l.length (lengthBits 0 l)
      D.input (compact l x) (grouped l g y) =
    grouped l g (matrix (bi D.op) x y) := by
  let T := (D.wide g).input
  let R := p.init.setup W h T
  have H := good (D.wide g)
  have eqx : packInput W p R (repeatMask (lengthBits 0 l) g) (compact l x) =
      addresses (row a b) (left g x) (layout l g) := by
    unfold packInput compact addresses
    rw [← row_apply,List.map_map]
    apply List.map_congr_left
    intro i _
    simp only [Function.comp_apply,← repeated]
    exact H.1 (left g x i)
  have eqy : packInput W p R 1 (grouped l g y) =
      addresses (row b (blocks c g)) (adjacent g y) (layout l g) := by
    unfold packInput grouped compact addresses
    rw [← row_apply,List.map_map]
    exact List.map_congr_left fun i _ => (by simp only [Function.comp_apply,one_mul];exact H.1 _)
  change ((machine Q).run p W h T (packInput W p R (repeatMask (lengthBits 0 l) g) _)
    (packInput W p R 1 _)).map (fun z => p.remove.eval W R z 0) = _
  rw [eqx,eqy,machine,lower_correct (D.wide g) good]
  change (addresses _ (Q.eval (bi (together g D.op)) _ _) _).map _ = _
  rw [lane_result Q ok]
  unfold addresses grouped compact
  rw [← row_apply,List.map_map]
  exact List.map_congr_left fun i _ => H.2.1 _

end
end ThinMatmul.WordRAM
