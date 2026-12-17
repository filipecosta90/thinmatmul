import PowerGuard
import GuardedTrials
namespace ThinMatmul.Cascade.Compile.Guarded
open BudgetTransfer ShortListScale WordRAM.Flat
variable {n n₁ n₂ D C L : ℕ} {ns : List ℕ} {ρ A : ℝ}

def Safe (D : ℕ) (ns : List ℕ) (t : Runtime ns.length) :=
  ∀ {m N a b : ℕ} {xs : List Entry} {p : Output a b ns.length},
    xs ∈ trials ns m → 2^ns.length*m ≤ N → a ≤ N → b ≤ N → t a b xs = some p →
      p.plan.emit.P.work ≤ Compile.envelope D N ns.length ∧ (extract p.plan).size ≤ disk D N ns.length

theorem initial (D : ℕ) : Safe D [] empty := by
  intro m N a b xs p hit le ha hb eq
  exact ⟨base D (subset hit) le ha hb eq,disk_start D (subset hit) le ha hb eq⟩

theorem add_stage (deg : Degree n L A (D*n)) (g : Reader n L ρ A)
    (lo : 0 ≤ ρ) (hi : ρ ≤ 1) (pos : 0 ≤ A) (write : Writes g)
    {f : Runtime ns.length} (prev : Safe D ns f) : Safe D (n::ns) (extend g f) := by
  intro m N a b xs p hit large ha hb eq
  obtain ⟨q,u,v,h,w,rest,rfl,pq,pu,pv,ph,pw,mem,amp⟩ := unroll hit large
  simp only [extend] at eq
  split at eq
  · next many =>
    split at eq
    · next good =>
      obtain ⟨v₀,hv₀,rfl⟩ := Option.map_eq_some_iff.mp eq
      obtain ⟨work,size⟩ := prev mem amp ph pw hv₀
      obtain ⟨copies,bound⟩ := bounded (g q many) deg lo hi pos many pq pu pv good.1
      constructor
      · have step := append_work v₀ (g _ many) good bound
        exact step.trans ((Nat.mul_le_mul_left _ work).trans_eq (by
          unfold Compile.envelope; rw [List.length_cons,pow_succ' _ ns.length]
          exact (mul_assoc ..).symm))
      · obtain ⟨_,⟨x,y⟩,⟨i,j,k⟩,⟨e,t⟩,r,s,z⟩ := bound
        have fr := footprint (B:=((g q many).batch u v good.1).val)
          (write _ many u v good.1) copies i j k t e x y r s z
        conv_rhs => rw [List.length_cons,disk]
        exact Nat.add_le_add (Nat.add_le_add (Nat.add_le_add ha hb) fr) size
    · contradiction
  · contradiction

theorem safe_all (L C : ℕ) : ∃ D, ∀ {n i j : ℕ} (M : Menu n i j C L),
    ∀ t ∈ M.routines, Safe D [n,i,j] t := by
  obtain ⟨D,h⟩ := universal_degree L (catalogCost L C)
  refine ⟨D,?_⟩
  intro n i j M t member
  have deg {l} (a : Station l C L) : Degree l L M.cap (D*l) := by
    rw [M.price]
    exact h l (by have := a.cat.large;omega)
  have cp : 0 ≤ M.cap := by
    rw [M.price]
    exact le_trans (by positivity) (le_max_left _ _)
  obtain ⟨a,_,hit⟩ := List.mem_flatMap.mp member
  obtain ⟨⟨b,c⟩,_,rfl⟩ := List.mem_map.mp hit
  intro m N x y xs p hx top hx₁ hy₁ eq
  exact add_stage (deg a) _ a.cat.lo a.cat.hi cp (wrote a _ M.price)
    (add_stage (deg b) _ b.cat.lo b.cat.hi cp (wrote b _ M.price)
      (add_stage (deg c) _ c.cat.lo c.cat.hi cp (wrote c _ M.price) (initial _))) hx top hx₁ hy₁ eq

end ThinMatmul.Cascade.Compile.Guarded
