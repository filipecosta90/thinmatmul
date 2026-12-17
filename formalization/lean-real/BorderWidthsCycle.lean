import BorderTiles

/-! Transfer the same diagonal count through cyclic relabeling. -/
set_option autoImplicit false
namespace ThinMatmul.Border
universe u

theorem cyclic {K : Type u} [Field K] {r a b c : ℕ}
    (h : Ranked r (multiplication K a b c)) :
    Ranked r (multiplication K b c a) := by
  refine h.cycle.transfer (Deg.select id Prod.swap Prod.swap ?_)
  rintro ⟨i,j⟩ ⟨k,x⟩ ⟨z,y⟩
  dsimp only [Tensor.cycle,multiplication,id,Prod.swap]
  split_ifs <;> grind

end ThinMatmul.Border
