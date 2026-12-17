import FiniteSlots

/-! Coding the sized lists, rows and rational masks in a stored seed.
All size tests are made on decoded integers. -/
set_option autoImplicit false
namespace ThinMatmul.BudgetTransfer.Flat.Stored
open Layer
variable {n P : ℕ} {A S : Type}

scoped instance sized [Encodable A] : Encodable (Table n A) :=
  Encodable.ofEquiv {l : List A // l.length = n}
    ⟨fun a => ⟨a.entries,a.len⟩,fun a => ⟨a.val,a.property⟩,fun _ => rfl,fun _ => rfl⟩

scoped instance line [Encodable S] [Encodable A] : Encodable (Row A S P) :=
  Encodable.ofEquiv ((S × A) × {l : List (S × A) // l.length ≤ P})
    ⟨fun a => (a.main,⟨a.extra,a.fit⟩),fun a => ⟨a.1,a.2.val,a.2.property⟩,
      fun _ => rfl,fun _ => rfl⟩

scoped instance mask : Encodable (Mask n) :=
  Encodable.ofEquiv (ℕ × ℕ × {j : ℕ // 0 < j} × Table n ℚ × List Bool)
    ⟨fun a => (a.lo,a.hi,⟨a.τ,a.positive⟩,a.grade,a.ticks),
      fun ⟨l,h,t,g,u⟩ => ⟨l,h,t.val,t.property,g,u⟩,fun _ => rfl,fun _ => rfl⟩

end ThinMatmul.BudgetTransfer.Flat.Stored
