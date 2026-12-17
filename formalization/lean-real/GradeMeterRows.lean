import GradeMeter

/-! All eight intervals of a column transform, plus the last identity
of a root segment, in stored order. Only the auxiliary address is read. -/
set_option autoImplicit false
set_option maxHeartbeats 850000
set_option maxRecDepth 4200
namespace ThinMatmul.IntegralAlgebra.Initial.Replay.GradeMeter
open SpareCopies Layer WindowPower
universe u
variable {F : Type u} [Lean.Grind.CommRing F] {P h n m d t H p : ℕ} {hm : 0 < m}
    {gs : SingleRun.Lists} {W : SmoothOrders.needed n gs → ℕ}
    (R : SmoothOrders.Reserved n H (SmoothOrders.lengthAt n gs) p m W)

def zero : Fraction := ⟨0,1⟩

def round (h p : ℕ) (a : List ℕ) :=
  [zero,fraction h p true a,fraction h p false a,fraction h p true a]

def bank (h : ℕ) (root : Bool) (a : List ℕ) :=
  round h 0 a ++ round h 1 a ++ if root then [zero] else []

theorem bank_len (h : ℕ) (root : Bool) (a : List ℕ) :
    (bank h root a).length = if root then 9 else 8 := by cases root <;> rfl

def grades {S : Type} (r : ChainRows.Ribbon hm S P) (i : S) :=
  r.bs.map (fun b => b.grade i)

theorem zero_value : zero.read = 0 := by simp [Fraction.read,zero]

omit [Lean.Grind.CommRing F] in
theorem block_values {S : Type} (g : Program F S ℚ P)
    {τ : ℕ} (ht : 0 < τ) (z : S) :
    ((PackedFourier.X.bands g ht).map fun b => b.grade z) =
    (g.map fun b => b.grade z) := by
  have e := congrArg (List.map (fun b : Layer.Block F S ℚ P => b.grade z))
    (Program.pieces_blocks g 0)
  rw [List.map_map] at e
  rwa [PackedFourier.X.bands,List.map_map]

theorem match_values {l : List (SpareCopies.Factor F)} (h p : ℕ) (r : F)
    (u : Decisions l) (small : ∀ a ∈ l, a.rows.size ≤ P) (z : cells (h+1) l) :
    ((matching h p r u small).map fun b => b.grade z) =
       (round h p (address h l z)).map Fraction.read := by
  simp only [matching,List.map_cons,run_grade,List.map_nil,round,zero_value]
  rfl

theorem all_values {l : List (SpareCopies.Factor F)} (h : ℕ) (r : F)
    (u : Decisions l) (small : ∀ a ∈ l, a.rows.size ≤ P) (z : cells (h+1) l) :
    ((eight h r u small).map fun b => b.grade z) =
       (round h 0 (address h l z) ++ round h 1 (address h l z)).map Fraction.read := by
  rw [eight,List.map_append,List.map_append,match_values,match_values]

theorem packet_values (t : ℕ) (z : cells (radius n+1) (rows R t)) :
    grades (one R t) z = (bank (radius n) true (address (radius n) (rows R t) z)).map Fraction.read := by
  unfold grades one
  dsimp only
  rw [block_values,timed,List.map_append,packet]
  erw [all_values]
  rw [bank]
  simp only [List.map_append,ite_true,List.map_cons,zero_value,List.map_nil]
  rfl

theorem column_values (l : List (ColumnX.Axis hm)) (a : Decisions l) (q : ColumnX.Good n l)
    (z : cells (radius n+1) l) :
    grades (ColumnX.stageOf l a q) z =
        (bank (radius n) false (address (radius n) l z)).map Fraction.read := by
  unfold grades ColumnX.stageOf
  dsimp only
  rw [block_values,ColumnX.short,all_values,bank]
  simp

end ThinMatmul.IntegralAlgebra.Initial.Replay.GradeMeter
