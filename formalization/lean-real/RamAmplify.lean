import RamPower

/-! Packed execution of the root template. Only the root's numeric
instruction array is used. Its addresses are interpreted directly,
with no new circuit search or compilation at the lifted shape. -/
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


theorem matrix_adjacent (μ : A →+ A →+ A) (x : Grid d e → A) (y : Grid e f → A) :
    matrix (bi (together g μ)) (left g x) (adjacent g y) =
      adjacent g (matrix (bi μ) x y) := by
  funext i k
  let ev := Pi.evalAddMonoidHom (fun _ : Fin g => A) k
  let z := fun j : Fin e =>
    (bi (together g μ)).apply (left g x (i.1,j)) (adjacent g y (j,i.2))
  change ev ((List.finRange e).map z).sum = _
  rw [← List.sum_map_hom]
  change ((List.finRange e).map (fun j => μ (x (i.1,j)) (adjacent g y (j,i.2) k))).sum = _
  by_cases hit : i.2.val*g+k.val < f
  · simp only [adjacent,hit,↓reduceDIte];rfl
  · simp [adjacent,hit]

def Program.amplify (F : Program) (p : Chip C) (W h g d₀ s a b c t d e f : ℕ)
    (T X Y : List ℕ) :=
  let P := expand d₀ s g T
  let r := p.init.setup W h P
  let u := packInput W p r (repeatMask s g) (singles s g (d*e) X)
  let v := packInput W p r 1 (align s g e f Y)
  let z := F.adapt p W r a b c t d e (blocks f g) u v
  unalign s g d f (z.map (fun w => p.remove.eval W r w 0))

theorem amplify_correct (D : Instance l) (good : p.Correct W h (layout l g))
    (hs : 0 < lengthBits 0 l) (hg : 0 < g) (hf : g ≤ f)
    (ha : 0 < a) (hc : 0 < c) (Q : MM a b c) (ok : Q.Correct) (t : ℕ)
    (rows : d ≤ a^t) (inner : e ≤ b^t) (cols : blocks f g ≤ c^t)
    (x : Grid d e → A) (y : Grid e f → A) :
    (machine Q).amplify p W h g l.length (lengthBits 0 l) a b c t d e f
      D.input (binary l g x) (binary l g y) =
    binary l g (matrix (bi D.op) x y) := by
  let T := (D.wide g).input
  let R := p.init.setup W h T
  have H := good (D.wide g)
  have eqx : packInput W p R (repeatMask (lengthBits 0 l) g) (compact l x) =
      encoded (layout l g) (left g x) := by
    unfold packInput compact encoded addresses
    rw [← row_apply,List.map_map]
    apply List.map_congr_left
    intro i _
    simp only [Function.comp_apply,← repeated]
    exact H.1 (left g x i)
  have eqy : packInput W p R 1 (grouped l g y) =
      encoded (layout l g) (adjacent g y) := by
    unfold packInput grouped compact encoded addresses
    rw [← row_apply,List.map_map]
    exact List.map_congr_left fun i _ => (by simp only [Function.comp_apply,one_mul];exact H.1 _)
  rw [Program.amplify,singles_eq hs hg,align_eq hs hg]
  rw [show p.init.setup W h (expand l.length (lengthBits 0 l) g D.input) = R from rfl]
  rw [eqx,eqy,adapt_correct (D.wide g) good ha hc Q ok t rows inner cols _ _]
  have to_out (u : Grid d (blocks f g) → Fin g → A) :
      (encoded (layout l g) u).map (fun w => p.remove.eval W R w 0) =
      compact (layout l g) u := by
    unfold encoded addresses compact
    rw [← row_apply,List.map_map]
    exact List.map_congr_left fun i _ => H.2.1 _
  change unalign _ _ _ _
    ((encoded _ (matrix (bi (together g D.op)) _ _)).map (fun w => p.remove.eval W R w 0)) = _
  rw [matrix_adjacent,to_out]
  exact unalign_eq hs hg hf _

def area (a b c : ℕ) := max (max (a*b) (b*c)) (a*c)

def Program.width (F : Program) (a b c : ℕ) := max F.work (area a b c)

/-- In one invocation the three reshapes, three linear passes, copies
of operand and result vectors, and dispatch each scan at most
width * area entries. Recursive product invocations are additional. -/
def Program.ticks (F : Program) (a b c : ℕ) : ℕ → ℕ
  | 0 => 1
  | t+1 => 10 * F.width a b c * area (a^t) (b^t) (c^t) +
      F.middle.length * F.ticks a b c t

theorem area_power (le : area a b c ≤ n) (t : ℕ) :
    area (a^t) (b^t) (c^t) ≤ n^t := by
  rw [area,← mul_pow,← mul_pow,← mul_pow]
  simp only [area,max_le_iff] at le
  exact max_le (max_le (Nat.pow_le_pow_left le.1.1 _) (Nat.pow_le_pow_left le.1.2 _))
    (Nat.pow_le_pow_left le.2 _)

theorem ticks_bound {F : Program} (le : F.width a b c ≤ n) (t : ℕ) :
    F.ticks a b c t ≤ (1+10*t)*n^t := by
  have sub := max_le_iff.mp le
  have rank : F.middle.length ≤ n := by
    have z := sub.1
    unfold Program.work at z
    omega
  induction t with
  | zero => simp [Program.ticks]
  | succ t ih =>
    rw [Program.ticks]
    exact (Nat.add_le_add (Nat.mul_le_mul (Nat.mul_le_mul_left 10 le) (area_power sub.2 t))
      (Nat.mul_le_mul rank ih)).trans (by rw [pow_succ];exact le_of_eq (by ring))

end
end ThinMatmul.WordRAM
