import CompactBank

/-! Normalize the two vector legs before storing a seed. No input or
output coordinate is lost. In particular, zero-cost banks no longer
need a separate register-size assumption. -/
set_option autoImplicit false
set_option maxHeartbeats 660000
set_option maxRecDepth 4096
namespace ThinMatmul.BudgetTransfer.Flat.Data
open ShortListScale IntegralAlgebra IntegralLayers Layer Transpose
open GroupedRect.Combine WindowPower
variable {m n d C I x y k : ℕ}
variable (a : Data I x y k m)

def rhs : Bank m (blocks I y k).size a.r :=
  ⟨a.u,a.Q,a.right,a.ys,fun i => (a.ports i).2.1⟩
def out : Bank m (blocks I x k).size a.r :=
  ⟨a.v,a.B,a.output,a.zs,fun i => (a.ports i).2.2⟩

def compact : Data I x y k m :=
  let u := a.rhs.trim
  let v := a.out.trim
  { a with
    u := u.width, v := v.width, Q := u.fan, B := v.fan,
    right := u.code, output := v.code, ys := u.input, zs := v.input,
    target := tab fun i => ((a.ports i).1,u.port i,v.port i) }

theorem compact_valid (h : a.Valid n d C) : a.compact.Valid n d C := by
  have U := a.rhs.sound (b:=bitCap n C) h.Y
  have V := a.out.sound (b:=bitCap n C) h.Z
  refine ⟨h.hm,?_,h.covers,h.last,h.pad,h.fits,h.growth,h.positive,h.grades,
    h.fan,h.steps,h.weight,h.size,?_,h.X,U.2.2,V.2.2,h.scale⟩
  · intro i j o
    refine Eq.trans ?_ (h.single i j o)
    unfold PowerDigits.single
    apply congrArg (GradedExpansion.Plan.sumOn _)
    funext w
    have f : a.compact.slotCode w = a.slotCode w := by
      simp only [slotCode,ports,compact,read_tab]
    have g : a.compact.rightCode w j = a.rightCode w j := by
      simp only [rightCode,ports,compact,read_tab]
      exact congrFun (congrFun U.1 (addr (blocks I y k) j)) w
    have r : a.compact.outputCode o w = a.outputCode o w := by
      simp only [outputCode,ports,compact,read_tab]
      exact congrFun (congrFun V.1 (addr (blocks I x k) o)) w
    rw [f,g,r]
    rfl
  · change ((I*(y*k)+a.rhs.trim.work:ℕ):ℝ) + ((a.r+a.out.trim.work:ℕ):ℝ) ≤ _
    rw [U.2.1,V.2.1]
    exact h.work

end ThinMatmul.BudgetTransfer.Flat.Data
