import ChainActiveRows

/-! For every block of one actual group it suffices to construct
the operation on its retained X rows for a single held history at a time.
The result includes passive histories, padding and all bit bounds. -/
namespace ThinMatmul.ChainRows.Prefix
open IntegralAlgebra
open PackedBranch (Group Job Shapes Dots)
open Machine.Space (ActiveBlock)
open SmoothOrders (commonBits)
noncomputable section
variable {m n D P t H I : ℕ} {hm : 0 < m} {bs : List (List Job)}
  {S : Type} {s : Schedule S} {F G : Shapes t} {V : Dots}

def Models (n D : ℕ) (reader : Group.Reader (K hm)) (I : ℕ) (pos : 0 < H) :
    {bs : List (List Job)} → {V : Dots} → {F G : Shapes t} → Group t H bs V F G → Prop
  | _,_,_,_,.done => True
  | _,_,_,_,.step q _ ok tail =>
    ActiveBlock n D reader I pos q ok ∧ Models n D reader I pos tail

theorem Models.blocks {reader : Group.Reader (K hm)} {pos : 0 < H} {g : Group t H bs V F G}
    (h : Models n D reader I pos g) (hn : 513 ≤ n) (hd : D ≤ n^5)
    (order : m ≤ 2^commonBits n) (nd : s.entries.Nodup) (wide : Machine.width n ≤ P) :
    Blocks n D 7 P (n^29) s (blockLimit n 39) reader I pos g := by
  induction g with
  | done => trivial
  | step q x ok g ih =>
    rw [Models] at h
    rw [Blocks]
    exact ⟨ActiveBlock.block hn hd order nd wide h.1,ih h.2⟩

end
end ThinMatmul.ChainRows.Prefix
