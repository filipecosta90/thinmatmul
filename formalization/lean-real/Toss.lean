import ThinMatmul.Dyadic

/-! Dyadic pairs at the ceiling-log mesh used on a single root. -/
namespace ThinMatmul.Border.Tail.Toss

def wide (n : Nat) := Dyadic.schedule ((n-1).log2+1) n

end ThinMatmul.Border.Tail.Toss
