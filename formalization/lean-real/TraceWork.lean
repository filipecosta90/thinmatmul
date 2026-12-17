import TraceTrials
namespace ThinMatmul.Cascade.Compile
open BudgetTransfer ShortListScale
open WordRAM.Flat (growth)
variable {n q d N a b u v h w L D m C : ℕ} {ρ A : ℝ}

def envelope (D N d : ℕ) := (growth*(limit D N)^4)^d * (10*(N*N))

def Bounded (D : ℕ) (t : Runtime d) :=
  ∀ {m N a b : ℕ} {xs : List Entry} {p : Output a b d}, xs ∈ trials d m → 2^d*m ≤ N →
    a ≤ N → b ≤ N → t a b xs = some p → p.plan.emit.P.work ≤ envelope D N d

theorem base (D : ℕ) : Bounded D empty := by
  intro m N a b xs p _ _ ha hb eq
  have e : Output.zero a b = p := Option.some.inj eq
  subst p
  rw [envelope,pow_zero,one_mul]
  exact (Straight.Script.vector_spec a b).2.trans (Nat.mul_le_mul_left _ (Nat.mul_le_mul ha hb))

theorem next (deg : Degree n L A D) (g : Reader n L ρ A)
    (lo : 0 ≤ ρ) (hi : ρ ≤ 1) (pos : 0 ≤ A)
    {f : Runtime d} (prev : Bounded D f) : Bounded D (extend g f) := by
  intro m N a b xs p hit large _ _ eq
  obtain ⟨q,u,v,h,w,rest,rfl,pq,pu,pv,ph,pw,mem,amp⟩ := unroll hit large
  simp only [extend] at eq
  split at eq
  · next many =>
    split at eq
    · next good =>
      obtain ⟨v₀,hv₀,rfl⟩ := Option.map_eq_some_iff.mp eq
      have bound := prev mem amp ph pw hv₀
      have step := append_work v₀ (g _ many) good (small deg _ lo hi pos many pq pu pv good.1)
      exact step.trans ((Nat.mul_le_mul_left _ bound).trans_eq (by
        unfold envelope; rw [pow_succ' _ d]; exact (mul_assoc ..).symm))
    · contradiction
  · contradiction

end ThinMatmul.Cascade.Compile
