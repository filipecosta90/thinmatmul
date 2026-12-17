import ThinMatmul.MultiHistory

/-! Local size conditions used by the first-map compiler. The three
storage bounds include all remaining factors. -/
namespace ThinMatmul.MultiState
open ThinMatmul.Interpolate
universe u
variable {K : Type u} {s t : Nat} {G H : Config s}

structure SafeBatch (L P A I U V W l p a b c r d m n : Nat) (rest : Fin t → Shape) : Prop where
  mpos : 0 < m
  npos : 0 < n
  bpos : 0 < b
  cpos : 0 < c
  upos : 0 < U
  wpos : 0 < W
  groups : 0 < copyCount I d m n
  dots : 0 < dotCount V p l
  positive : ∀ i, 0 < (rest i).x ∧ 0 < (rest i).y ∧ 0 < (rest i).z
  length : l ≤ L
  digits : d ≤ L
  order : m+n-1 ≤ P
  split : (p+1)*(b+r+a) ≤ P
  slotsX : I*(a+1)^l * (U*(W*(List.ofFn (Shape.x ∘ rest)).prod)) ≤ A
  slotsY : I*V*(b+r)^l * (U*(List.ofFn (Shape.y ∘ rest)).prod) ≤ A
  slotsZ : I*V*(b+r+a)^l * (W*(List.ofFn (Shape.z ∘ rest)).prod) ≤ A

namespace History
def count {G H : Config s} : History K G H → Nat
  | .stay _ => 0
  | .batch .. => 1
  | .thenDo f g => f.count + g.count
  | .turn f => f.count
  | .reflect f => f.count

def Safe {G H : Config s} : History K G H → Nat → Nat → Nat → Prop
  | .stay _, _, _, _ => True
  | @batch _ _ l _ I U V W p a b c d m n r _ rest _ _ _ _ _ _, L, P, A =>
      SafeBatch L P A I U V W l p a b c r d m n rest
  | .thenDo f g, L, P, A => f.Safe L P A ∧ g.Safe L P A
  | .turn f, L, P, A => f.Safe L P A
  | .reflect f, L, P, A => f.Safe L P A

end History
end ThinMatmul.MultiState
