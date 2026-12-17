import StoreFields
import FiniteSeed

/-! A reversible encoding of every field in one prime's local program.
No semantic tests on linear maps or real inequalities are required. -/
set_option autoImplicit false
set_option maxRecDepth 5000
set_option maxHeartbeats 650000
namespace ThinMatmul.BudgetTransfer.Flat.Stored
open StoppedList
variable {j s I x y k m : ℕ}

abbrev Positions (j s : ℕ) :=
  {p : Table j (Fin s) × Table s (Option (Fin j)) //
    ∀ a i, p.2.read a = some i ↔ p.1.read i = a}

structure Shape where
  j : ℕ
  s : ℕ
  u : ℕ
  v : ℕ
  r : ℕ
  P : ℕ
  Q : ℕ
  B : ℕ
  D : ℕ
  e : ℕ

scoped instance shape : Encodable Shape :=
  Encodable.ofEquiv (ℕ × ℕ × ℕ × ℕ × ℕ × ℕ × ℕ × ℕ × ℕ × ℕ)
    ⟨fun a => (a.j,a.s,a.u,a.v,a.r,a.P,a.Q,a.B,a.D,a.e),
     fun ⟨j,s,u,v,r,p,q,b,d,e⟩ => ⟨j,s,u,v,r,p,q,b,d,e⟩,fun _ => rfl,fun _ => rfl⟩

abbrev Payload (I x y k m : ℕ) (a : Shape) :=
  Positions a.j a.s × Code m a.s a.P × Code m a.u a.Q × Code m a.v a.B ×
    Table a.j (Option (Input I x y)) ×
    Table (GroupedRect.Combine.blocks I y k).size (Fin a.u) ×
    Table (GroupedRect.Combine.blocks I x k).size (Fin a.v) ×
    Table a.r (Fin a.s × Fin a.u × Fin a.v) × List (Mask a.s)

scoped instance program : Encodable (Data I x y k m) :=
  Encodable.ofEquiv (Σ a : Shape, Payload I x y k m a)
    ⟨fun a => ⟨⟨a.j,a.s,a.u,a.v,a.r,a.P,a.Q,a.B,a.D,a.exponent⟩,
        ⟨(a.place,a.fromSlot),a.agreement⟩,a.first,a.right,a.output,a.keys,a.ys,a.zs,a.target,a.tests⟩,
      fun ⟨a,p,f,r,z,w,u,v,h,t⟩ =>
        ⟨a.j,a.s,a.u,a.v,a.r,a.P,a.Q,a.B,a.D,a.e,p.val.1,p.val.2,p.property,f,r,z,w,u,v,h,t⟩,
      fun _ => rfl,fun _ => rfl⟩

end ThinMatmul.BudgetTransfer.Flat.Stored
