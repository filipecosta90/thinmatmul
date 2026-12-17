import GradeMeterFlat

/-! Exact indexed grade generation on flat rows of both concrete
Fourier machines. The description stores only local orders, the
occupied prefix length, and one Boolean for the final root scaling. -/
set_option autoImplicit false
set_option maxHeartbeats 1500000
set_option maxRecDepth 6000
set_option cleanup.letToHave false
namespace ThinMatmul.IntegralAlgebra.Initial.Replay.GradeMeter
open SpareCopies Layer ChainRows
open Population (ell)
variable {P h n m d t H p b c N : ℕ} {hm : 0 < m} {I J : Type}
    {gs : SingleRun.Lists} {W : SmoothOrders.needed n gs → ℕ}
    (R : SmoothOrders.Reserved n H (SmoothOrders.lengthAt n gs) p m W)

private theorem bands_len {S : Type} (f : Program (K hm) S ℚ P) {τ : ℕ} (ht : 0 < τ) :
    (PackedFourier.X.bands f ht).length = f.length := by
  simpa [PackedFourier.X.bands] using congrArg List.length (Program.pieces_blocks f 0)

structure Form where
  root : Bool
  dims : List ℕ
  occupied : ℕ

def Form.get (f : Form) (h k : ℕ) := emit h f.root f.dims f.occupied k

def space (h : ℕ) : List ℕ → ℕ
  | [] => 1
  | a::l => (h+1)*a*space h l

def form (h : ℕ) (root : Bool) (sizes : List ℕ) (b c : ℕ) : Form :=
  ⟨root,sizes,b*(c*space h sizes)⟩

theorem space_eq (h : ℕ) (l : List (SpareCopies.Factor (K hm))) :
    space h (dims l) = Layer.space h l := by
  induction l with
  | nil => rfl
  | cons a l ih =>
    change (h+1)*a.rows.size*space h (dims l) = (h+1)*a.rows.size*Layer.space h l
    rw [ih]

theorem length_eq (h b c : ℕ) (root : Bool) (l : List (SpareCopies.Factor (K hm))) :
    (form h root (dims l) b c).occupied = (layoutRows h b c l).size := by
  simp [form,layoutRows,Parallel.copies,Layout.cell_size,space_eq]

def formTask (d t : ℕ) :=
  form (radius n) true (dims (rows R t)) (idle n d t) (suffixSize R d t)

def formIssue (l : List (ColumnX.Axis hm)) (n d b : ℕ) :=
  form (radius n) false (dims l) b (ColumnX.suffix l n d)

theorem task_eq (fit : t*(n+1) ≤ d*ell n^2) (ht : t ≤ 2*d)
    (e : Address n d (2*d) ≃ Slice n d t) (k : Place n d) :
    grades (task R fit ht e) k = ((formTask R d t).get (radius n) k.val).map Fraction.read := by
  let _ : DecidableEq (cells (radius n+1) (rows R t)) := (Decisions.copies (roots R) t).cellsEq (radius n+1)
  have len : (one R t).bs.length = count true := by
    unfold one
    dsimp only
    rw [bands_len]
    rfl
  unfold formTask Form.get
  rw [length_eq]
  exact placed (h:=radius n) (l:=rows R t) (b:=idle n d t) (c:=suffixSize R d t)
    (frame_size R fit ht) (frame_nd R d t) (entry R fit e) (exit R fit e)
    (one R t) true len (packet_values R t) k

theorem issue_eq (l : List (ColumnX.Axis hm)) (a : Decisions l) (hn : 513 ≤ n)
    (q : ColumnX.Good n l) (fit : l.length ≤ d*ell n^2)
    (e : I ≃ Fin b) (src dst : ColumnX.Address l I n d ↪ Fin N)
    (enough : b * ColumnX.padded n d * ColumnX.volume l ≤ N) (k : Fin N) :
    grades (ColumnX.issue l a hn q fit e src dst enough) k =
      ((formIssue l n d b).get (radius n) k.val).map Fraction.read := by
  let _ := a.cellsEq (radius n+1)
  have len : (ColumnX.stageOf l a q).bs.length = count false := by
    unfold ColumnX.stageOf
    dsimp only
    rw [bands_len]
    rfl
  unfold formIssue Form.get
  rw [length_eq]
  exact placed (h:=radius n) (l:=l) (b:=b) (c:=ColumnX.suffix l n d)
    ((ColumnX.slots_size l hn fit b).trans enough) (ColumnX.slots_nd l q d b)
    (ColumnX.getInput l a hn q fit e src) (ColumnX.getOutput l a hn q fit e dst)
    (ColumnX.stageOf l a q) false len (column_values l a q) k

end ThinMatmul.IntegralAlgebra.Initial.Replay.GradeMeter
