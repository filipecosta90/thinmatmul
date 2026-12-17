import ThinMatmul.LayerTraceNormalize
import ThinMatmul.LayerPacking

/-!
# Compiling traces to physical chains

The compiler postpones each partial wiring to the next input mask.
Only one unpadded volume bound and one reserve bound are needed for
a full sequence. No intermediate coordinate type needs an inhabitant.
-/

namespace ThinMatmul.Layer
open Lean.Grind
universe u
variable {K : Type u} [Field K] {I J L : Type} {W P A t N C : Nat}

namespace Chain

def Small : {J : Type} → Chain K I J → Nat → Nat → Nat → Prop
  | _, .start, _, _, _ => True
  | _, .route a _, W, P, A => Small a W P A
  | _, .next a b, W, P, A => Small a W P A ∧ b.Small W P A ∧ 0 < b.d

theorem fits_of_small (c : Chain K I J) (h : c.Small W P A)
    (reserve : ∀ d : Nat, 0 < d → d ≤ W → ((C+1)*(d*2))^d ≤ t) (pos : 0 < C)
    (space : (C+1)*(t*A) ≤ C*N) : c.Fits t N P W := by
  induction c with
  | start => exact True.intro
  | route _ _ ih => exact ih h
  | next _ b ih =>
    rw [Small] at h
    obtain ⟨ha,⟨hd,hp,hv⟩,positive⟩ := h
    refine ⟨ih ha,b.fits_of_space hp positive hd (reserve _ positive hd) pos ?_⟩
    rw [Nat.mul_assoc t]
    exact Nat.le_trans (Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ hv)) space

end Chain
namespace Trace

theorem compile (a : Trace K I J) (base : I)
    (hw : 0 < W) (hp : 0 < P) (ha : 0 < A) (h : a.Small W P A) :
    ∃ (U : Type) (c : Chain K I U) (f : J → Option U),
      Nonempty U ∧ c.count = a.count ∧ c.Small W P A ∧
      ∀ x, read f (c.eval x) = a.eval x := by
  induction a with
  | start =>
    exact ⟨I,.start,some,⟨base⟩,rfl,True.intro,fun _ => rfl⟩
  | wire a g ih =>
    obtain ⟨U,c,f,u,count,fits,ok⟩ := ih h
    refine ⟨U,c,fun j => (g j).bind f,u,count,fits,?_⟩
    intro x
    rw [eval,Function.comp_apply,← ok]
    funext j
    simp only [read]
    cases g j <;> rfl
  | next a b ih =>
    rw [Small] at h
    obtain ⟨U,c,f,⟨u⟩,count,fits,ok⟩ := ih h.1
    obtain ⟨d,hd,pos,eq⟩ := (b.mask f u).normalize u hw hp ha h.2
    refine ⟨_,c.next d,fun j => some (some j),⟨none⟩,congrArg (·+1) count,
      ⟨fits,hd,pos⟩,?_⟩
    intro x
    funext j
    change d.eval (c.eval x) (some j) = b.eval (a.eval x) j
    rw [eq,Pass.mask_eval,ok]

theorem toChain (a : Trace K I J) (b : Pass K J L) (base : I)
    (hw : 0 < W) (hp : 0 < P) (ha : 0 < A) (h : (a.next b).Small W P A) :
    ∃ c : Chain K I L, c.eval = (a.next b).eval ∧ c.count = a.count + 1 ∧ c.Small W P A := by
  rw [Small] at h
  obtain ⟨U,c,f,⟨u⟩,count,fits,ok⟩ := a.compile base hw hp ha h.1
  obtain ⟨d,hd,pos,eq⟩ := (b.mask f u).normalize u hw hp ha h.2
  refine ⟨(c.next d).route some,?_,congrArg (·+1) count,⟨fits,hd,pos⟩⟩
  funext x j
  change d.eval (c.eval x) (some j) = b.eval (a.eval x) j
  rw [eq,Pass.mask_eval,ok]

end Trace
end ThinMatmul.Layer
