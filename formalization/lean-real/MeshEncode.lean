import MeshParse

/-! Reconstruct each issued circuit from a short sequence of integer
instructions. All real indices disappear from that sequence. -/
set_option autoImplicit false
set_option maxHeartbeats 1400000
set_option maxRecDepth 5300
set_option cleanup.letToHave false
namespace ThinMatmul.Aspect.Mesh
open Scale
open Splits.Mesh (Guard makeSize emit)
open ShortListScale (Φ)
open Population (r ell)
open SingleRun (loan)
open ThinMatmul.Shape (gain)
variable {a b c n d i j k M B : ℕ} {s : Size}
open Splits.Mesh (accept accept_iff)
attribute [local csimp] Engine.amount_eq Engine.stretch_eq

def window (M : ℕ) := (M+2)^2

def Encoded (M : ℕ) (p : Recipe a b c) :=
  ∃ l : List Token, parse M l = some ⟨a,b,c,p⟩ ∧
    l.length = p.length ∧ ∀ t ∈ l, t.Small (window M)

theorem extras (M : ℕ) : 3 ≤ window M ∧ M ≤ window M := by
  unfold window
  rw [sq]
  constructor <;> nlinarith [Nat.zero_le M,Nat.zero_le (M*M)]

theorem encodable (p : Recipe a b c) (sm : ∀ j ∈ p.args, j ≤ M) : Encoded M p := by
  have a₀ := (extras M).1
  have b₀ := (extras M).2
  induction p with
  | direct a b c =>
    simp [Script.args] at sm
    refine ⟨[⟨0,a,b,c,0,0,0⟩],rfl,rfl,?_⟩
    simp [Token.Small]
    omega
  | @tile a b c d e f i j k w hd hf aa bb cc ih =>
    rw [Script.args,List.forall_mem_append] at sm
    obtain ⟨l,r,len,ok⟩ := ih sm.2
    have m := sm.1
    simp at m
    refine ⟨⟨1,a,b,c,i,j,k⟩::l,?_,by rw [List.length_cons,len];rfl,?_⟩
    · simp only [parse,r,Option.bind,lay,dite_eq_left
        (show 0<d ∧ 0<f ∧ i≤a*d ∧ j≤b*e ∧ k≤c*f from ⟨hd,hf,aa,bb,cc⟩)]
    · rw [List.forall_mem_cons]
      exact ⟨by unfold Token.Small;dsimp;omega,ok⟩
  | @orient a b c i j k w ord ih =>
    rw [Script.args,List.forall_mem_append] at sm
    obtain ⟨l,r,len,ok⟩ := ih sm.2
    have m := sm.1
    simp at m
    refine ⟨⟨3,0,0,0,i,j,k⟩::l,?_,by rw [List.length_cons,len];rfl,?_⟩
    · simp only [parse,r,Option.bind,twist,dite_eq_left ord]
    · rw [List.forall_mem_cons]
      exact ⟨by unfold Token.Small;dsimp;omega,ok⟩
  | @batch a b c n d B z w ha hb hc u h hn hd ih =>
    rw [Script.args,List.forall_mem_append] at sm
    obtain ⟨l,r,len,ok⟩ := ih sm.2
    have m := sm.1
    simp only [List.forall_mem_cons] at m
    cases h with
    | @ints x y z _ _ g size =>
      have w₀ : x ≤ window M :=
        size.trans (Nat.pow_le_pow_left (Nat.add_le_add_right m.1 _) _)
      have pp := g.cb
      have qq := g.ba
      have a₁ : 2^(n*d) ≤ M := m.2.2.2.2.2.2.2.2.2.1
      refine ⟨⟨2,x,y,z,n,d,0⟩::l,?_,by rw [List.length_cons,len];rfl,?_⟩
      · have e := And.intro ha (And.intro hb (And.intro hc
          (And.intro a₁ (And.intro size (accept_iff.mpr g)))))
        simp only [parse,r,Option.bind,stack,dite_eq_left e]
      · rw [List.forall_mem_cons]
        exact ⟨by unfold Token.Small;dsimp;omega,ok⟩

end ThinMatmul.Aspect.Mesh
