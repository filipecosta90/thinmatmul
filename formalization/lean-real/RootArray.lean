import RootProgram

namespace ThinMatmul.IntegralAlgebra.Initial
open SmoothOrders (needed lengthAt Reserved)
open SingleRun.Spare (start)
noncomputable section
variable {m n d p H : ℕ} {gs : SingleRun.Lists} {W : needed n gs → ℕ}
  (R : Reserved n H (lengthAt n gs) p m W)

def stars (C n d : ℕ) := start C n d * 2^(2*C*d)

def rootCopies (C : ℕ) (hn : 513 ≤ n) (hu : d ≤ n^5) :=
  Graded.copies (stars C n d) (initialProgram R hn hu)

abbrev MatrixSlot (C n d : ℕ) := Fin (stars C n d) × Place n d

end
end ThinMatmul.IntegralAlgebra.Initial
