import ThinMatmul.FiniteFormula

/-!
# Combining integral lists before grouping vectors

Each cleared formula computes an integer multiple of the same matrix
product. Concatenate product wires, scale the output maps by the
Bézout coefficients, and concatenate only the exceptional first rows.
The ordinary rows of every summand use exactly the same entry labels.
-/

namespace ThinMatmul.IntegralCombine
open ThinMatmul.FiniteFormula ThinMatmul.ScanCircuit ThinMatmul.PowerFormula
variable {b k r e s f : Nat}

def eval (F : Raw Int b k r e) (X : Grid b b → Int) (Y : Grid b k → Int) (o : Grid b k) :=
  sumOn (List.finRange r) fun w => F.output o w *
    (ScanCircuit.dot (grid b b).entries F.left (F.choose w) X * ScanCircuit.dot (grid b k).entries F.right w Y)

def target (X : Grid b b → Int) (Y : Grid b k → Int) (o : Grid b k) :=
  sumOn (List.finRange b) fun j => X (o.1,j)*Y (j,o.2)

def Multiple (F : Raw Int b k r e) (a : Int) :=
  ∀ X Y o, eval F X Y o = a * target X Y o

def embed (i : Fin e → Fin f) : Row b e → Row b f
  | .inl a => .inl a
  | .inr j => .inr (i j)

def append (c : Int) (F : Raw Int b k r e) (G : Raw Int b k s f) :
    Raw Int b k (r+s) (e+f) where
  extra := Fin.addCases F.extra G.extra
  choose := Fin.addCases (fun w => embed (Fin.castAdd f) (F.choose w))
    (fun w => embed (Fin.natAdd e) (G.choose w))
  right := Fin.addCases F.right G.right
  output o := Fin.addCases (fun w => c * F.output o w) (G.output o)

theorem old_row (c : Int) (F : Raw Int b k r e) (G : Raw Int b k s f) (a : Row b e) :
    (append c F G).left (embed (Fin.castAdd f) a) = F.left a := by
  cases a <;> simp only [append,embed,Raw.left,Fin.addCases_left]

theorem new_row (c : Int) (F : Raw Int b k r e) (G : Raw Int b k s f) (a : Row b f) :
    (append c F G).left (embed (Fin.natAdd e) a) = G.left a := by
  cases a <;> simp only [append,embed,Raw.left,Fin.addCases_right]

theorem split_range (r s : Nat) : List.finRange (r+s) =
    (List.finRange r).map (Fin.castAdd s) ++ (List.finRange s).map (Fin.natAdd r) := by
  apply List.ext_getElem (by simp)
  intro i hi hj
  apply Fin.ext
  by_cases h : i < r
  · rw [List.getElem_append_left (by simpa using h)]
    simp
  · rw [List.getElem_append_right (by simp; omega)]
    simp
    omega

theorem eval_append (c : Int) (F : Raw Int b k r e) (G : Raw Int b k s f)
    (X : Grid b b → Int) (Y : Grid b k → Int) (o : Grid b k) :
    eval (append c F G) X Y o = c * eval F X Y o + eval G X Y o := by
  have left := old_row c F G
  have right := new_row c F G
  simp only [append] at left right
  unfold eval
  rw [split_range, sum_append, sum_map, sum_map]
  simp only [append,Fin.addCases_left,Fin.addCases_right,ScanCircuit.dot,left,right,Int.mul_assoc,sumOn_mul]

structure Piece (b k : Nat) where
  products : Nat
  exceptional : Nat
  formula : Raw Int b k products exceptional
  multiplier : Int
  coefficient : Int
  multiple : Multiple formula multiplier

def combine : (l : List (Piece b k)) →
    Raw Int b k (l.map Piece.products).sum (l.map Piece.exceptional).sum
  | [] => ⟨Fin.elim0,Fin.elim0,Fin.elim0,fun _ => Fin.elim0⟩
  | p::l => append p.coefficient p.formula (combine l)

def combination (l : List (Piece b k)) :=
  sumOn l fun p => p.coefficient * p.multiplier

theorem eval_combine (l : List (Piece b k)) : Multiple (combine l) (combination l) := by
  intro X Y o
  induction l with
  | nil =>
    change (0:Int) = 0 * _
    simp
  | cons p l ih =>
    change eval (append p.coefficient p.formula (combine l)) X Y o = _
    rw [eval_append,p.multiple,ih]
    simp only [combination,sumOn_cons,Int.add_mul,Int.mul_assoc]

theorem correct (l : List (Piece b k)) (one : combination l = 1) : (combine l).Correct := by
  intro X Y o
  have h := eval_combine l X Y o
  rw [one,Int.one_mul] at h
  exact h

/-- One selected first row for each product wire, retaining repetitions. -/
def wires (F : Raw Int b k r e) := (List.finRange r).map F.choose

/-- The product count is the sum of the separate product counts.
    The ordinary list has b² rows, independently of the number of
    summands. Only the exceptional count is summed. -/
theorem combining_lists (l : List (Piece b k)) (one : combination l = 1) :
    ∃ F : Raw Int b k (l.map Piece.products).sum (l.map Piece.exceptional).sum,
      F.Correct ∧ (wires F).length = (l.map Piece.products).sum ∧
      (rows b (l.map Piece.exceptional).sum).entries.Nodup ∧
      (rows b (l.map Piece.exceptional).sum).entries.countP (fun i => !marked i) = b*b ∧
      (rows b (l.map Piece.exceptional).sum).entries.countP marked =
        (l.map Piece.exceptional).sum :=
  ⟨combine l,correct l one,by simp [wires],rows_nd,counts _ _⟩

end ThinMatmul.IntegralCombine
