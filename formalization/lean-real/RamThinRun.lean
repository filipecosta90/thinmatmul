import RamThinFactor
import RamInteger
import RamGenerator
import RamCut

/-! Specialize the interpreter to bounded thin templates. The search certifies
existence of an executable program. The execution estimate budgets a separate
initial charge z, and does not estimate the running time of exhaustive search. -/
namespace ThinMatmul.WordRAM
open Real Cascade Straight PackedRam
noncomputable section

variable {a b c d e f h t N : ℕ} {x y u v ρ ε δ R K A B γ : ℝ}


variable {C Z H : ℕ}

private theorem issued {D : ℕ} {Q : MM a b c} (ok : Q.Correct) (work : Q.work ≤ D*(a*c)) :
    ∃ P : MM a b c, generate a b c (D*(a*c)) = some (machine P) ∧
      P.Correct ∧ P.work ≤ D*(a*c) := by
  obtain ⟨_,P,hit,rfl,v,_,w⟩ := generate_ok work ok
  rw [machine,work_lower] at w
  exact ⟨P,hit,v,w⟩

theorem Factors.packed {U : Type} [AddCommGroup U] {l : List (Digit U)}
    (F : Factors δ R) (s : ThinShape δ ρ ε y d e f h t)
    (d₀ : 0 < d) (e₀ : 0 < e) (f₀ : 0 < f)
    (hh : 0 < h) (budget : 2^(16*h) ≤ d*f) (long : h ≤ f)
    (hs : 0 < lengthBits 0 l) (size : lengthBits 0 l ≤ C*h) (ok : Valid l) (Z : ℕ) :
    let D := factorCost R (ε/4)
    ∃ a b c : ℕ, ∃ P : Program, generate a b c (D*(a*c)) = some P ∧
      ∀ z ≤ Z*(a*c)^t, Amplified l P C h a b c t d e f z
        (rootRate t C D Z * 4 * blocks (d*f*lengthBits 0 l) h) := by
  intro D
  obtain ⟨a,b,c,ra,rb,rc,ha,hc,side,Q,good,work⟩ := F _ _ _ _ _ _ _ _ s d₀ e₀ f₀
    (lanes h (lengthBits 0 l)) (lanes_pos _ _) (small_groups hh _)
  obtain ⟨P,hit,valid,bill⟩ := issued good work
  exact ⟨a,b,c,machine P,hit,fun _ initial =>
    from_root hh budget long hs size ok ha hc ra rb.1 rc P valid side bill initial le_rfl⟩

theorem Factors.signed (F : Factors δ R) (s : ThinShape δ ρ ε y d e f h t)
    (d₀ : 0 < d) (e₀ : 0 < e) (f₀ : 0 < f)
    (hh : 0 < h) (budget : 2^(16*h) ≤ d*f) (long : h ≤ f)
    (small : e ≤ 2^(C*h)) (size : H ≤ 2^(C*h)) (x : e ≤ d) (y : e ≤ f) (Z : ℕ) :
    let D := factorCost R (ε/4)
    ∃ a b c : ℕ, ∃ P : Program, generate a b c (D*(a*c)) = some P ∧
      ∀ z ≤ Z*(a*c)^t, Signed.Exact P (3*C+2) h H a b c t d e f z
        ((rootRate t (3*C+2) D Z * 4 * (3*C+2) + 96) * (d*f)) := by
  intro D
  obtain ⟨a,b,c,ra,rb,rc,ha,hc,side,Q,good,work⟩ := F _ _ _ _ _ _ _ _ s d₀ e₀ f₀ 1
    (by decide) hh
  have one : blocks f 1 = f := by simp [blocks]
  rw [one] at rc
  obtain ⟨P,hit,valid,bill⟩ := issued good work
  exact ⟨a,b,c,machine P,hit,fun _ initial =>
    Signed.from_template hh budget long small size x y ha hc ra rb.1 rc P valid side bill initial le_rfl⟩

end
end ThinMatmul.WordRAM
