import WindowSpread
set_option autoImplicit false
set_option cleanup.letToHave false
namespace ThinMatmul.IntegralAlgebra.Recover
open VectorBranch
open MultiTensor (Tensor Restriction delta)
open PackedHistory (Batch Rank Active)
open PackedRestriction (Siblings)
open PackedBranch PackedBranch.Parallel
attribute [local instance high] wired
variable {m P B l d s I Q V U W n a b c r : ℕ} {hm : 0 < m}
  {t : Batch} {j : Job} {R : Type}

variable {X : Type} {xs : List X} {Y : R → Type} {ys : ∀ i, List (Y i)}
  {F : ∀ i, Y i → X → K hm} {L : Type} {h : L → R}

@[macro_inline] def joint_read (all : ∀ i, i ∈ xs) (inj : Function.Injective h)
    (c : Run P B d (fun (y : Σ q, Y q) x => F y.1 y.2 x)) :
    Spread P B d False xs (fun i => ys (h i)) (fun i => F (h i)) := by
  apply Spread.all
  let j (y : Σ i, On (ys (h i))) : Σ i, Y i := ⟨h y.1,y.2.val⟩
  have ji : Function.Injective j := by
    rintro ⟨i,u⟩ ⟨k,v⟩ e
    obtain rfl : i = k := inj (congrArg Sigma.fst e)
    exact congrArg (Sigma.mk i) (Subtype.ext (eq_of_heq (Sigma.mk.inj e).2))
  exact ((SeqCode.ofRun c).input j ji (G:=fun y x => F (h y.1) y.2.val x)
    (fun _ _ => rfl)).output (full all) (fun _ _ => rfl)

@[macro_inline] def joint_held (all : ∀ i, i ∈ xs) (c : ∀ i, Run P B d (F i)) :
    Spread P B d True xs ys F := by
  intro I i h _ one
  have hi := one trivial
  · let j (y : Σ k, On (ys (h k))) : Y (h i) := (hi.elim y.1 i) ▸ y.2.val
    have ji : Function.Injective j := by
      rintro ⟨k,u⟩ ⟨l,v⟩ e
      obtain rfl := hi.elim i k
      obtain rfl := hi.elim i l
      exact congrArg (Sigma.mk i) (Subtype.ext e)
    let v := (SeqCode.ofRun (c (h i))).input j ji (G:=fun y x => F (h y.1) y.2.val x)
      (by rintro ⟨k,u⟩ x; obtain rfl := hi.elim i k; rfl)
    exact v.output (full all) (fun _ _ => rfl)

end ThinMatmul.IntegralAlgebra.Recover
