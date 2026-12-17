import WindowSearch
set_option autoImplicit false
set_option cleanup.letToHave false
namespace ThinMatmul.IntegralAlgebra.Recover
open VectorBranch
open IntegralLayers (Coeff Factor raw cleared exponent)
open MultiTensor (delta)
open Panel (total)
open BodyColumns.Action (extend extend_bits extend_run pad pad_image)
attribute [local instance high] wired
attribute [local instance] Lean.Grind.Semiring.natCast
variable {m P B d t : ℕ} {hm : 0 < m} {I : Type}
def front {S : Type} (fs : StepList hm S P) (le : fs.length ≤ d+1)
    (bits : ∀ f ∈ cleared fs, EdgeBits m B f) (e : exponent fs = 0) :
    Σ g : Stack.Plain hm P S, {gs : StepList hm S P // gs.length ≤ d ∧ exponent gs = 0 ∧
      EdgeBits m B (Factor.cleared ⟨0,g⟩) ∧
      (∀ f ∈ cleared gs, EdgeBits m B f) ∧
      ∀ v, Layer.run (raw fs) v = Layer.run (raw gs) (Layer.applyStep (Factor.raw ⟨0,g⟩) v)} := by
  cases fs with
  | nil =>
    refine ⟨fun i => Layer.Row.single i (Coeff.idle _ _ 0),[],Nat.zero_le _,rfl,?_,bits,?_⟩
    · intro i z hz
      obtain rfl := List.mem_singleton.mp hz
      simp only [Factor.cleared,IntegralLayers.coeffs,Layer.Row.single,Coeff.idle,
        Lean.Grind.Semiring.pow_zero]
      exact Height.weaken (IntegralAlgebra.one _).height Nat.one_le_two_pow
    · intro v
      exact (Factor.idle_raw (h:=(extension hm).h) (L:=(m:E m)) (P:=P) (m:=0) v).symm
  | cons f fs =>
    obtain ⟨k,g⟩ := f
    change k + exponent fs = 0 at e
    obtain ⟨rfl,h⟩ := Nat.add_eq_zero_iff.mp e
    exact ⟨g,fs,Nat.le_of_succ_le_succ le,h,bits _ List.mem_cons_self,
      fun f hf => bits f (List.mem_cons_of_mem _ hf),fun _ => rfl⟩

variable {X : I → Type}

def parallel (fs : ∀ i, StepList hm (X i) P) (le : ∀ i, (fs i).length ≤ d)
    (bits : ∀ i, ∀ f ∈ cleared (fs i), EdgeBits m B f) (e : ∀ i, exponent (fs i) = 0) :
    {gs : StepList hm (Σ i, X i) P // gs.length = d ∧ exponent gs = 0 ∧
      (∀ f ∈ cleared gs, EdgeBits m B f) ∧
      ∀ v i x, Layer.run (raw gs) v ⟨i,x⟩ =
        Layer.run (raw (fs i)) (fun y => v ⟨i,y⟩) x} := by
  induction d generalizing fs with
  | zero =>
    refine ⟨[],rfl,rfl,by simp [cleared],?_⟩
    intro v i x
    rw [List.eq_nil_of_length_eq_zero (Nat.eq_zero_of_le_zero (le i))]
    rfl
  | succ d ih =>
    let h₀ := fun i => front (fs i) (le i) (bits i) (e i)
    let g := fun i => (h₀ i).1
    let l := fun i => (h₀ i).2.val
    have hl := fun i => (h₀ i).2.property.1
    have he := fun i => (h₀ i).2.property.2.1
    have hg := fun i => (h₀ i).2.property.2.2.1
    have hb := fun i => (h₀ i).2.property.2.2.2.1
    have eq (i : I) (v) : Layer.run (raw (fs i)) v = Layer.run (raw (l i)) (Layer.applyStep (Factor.raw ⟨0,g i⟩) v) :=
      (h₀ i).2.property.2.2.2.2 v
    obtain ⟨gs,len,scale,h,eval⟩ := ih l hl hb he
    refine ⟨Stack.first g::gs,by simp [len],?_,?_,?_⟩
    · exact (congrArg (0 + ·) scale).trans rfl
    · intro f hf
      exact (List.mem_cons.mp hf).elim (fun e => e ▸ Stack.bits_first g hg) (h f)
    · intro v i x
      change Layer.run (raw gs) (Layer.applyStep (Stack.first g).raw v) _ = _
      rw [eval,eq i]
      exact congrArg (fun u => Layer.run (raw (l i)) u x) (funext (Stack.run_first g v i))

end ThinMatmul.IntegralAlgebra.Recover
