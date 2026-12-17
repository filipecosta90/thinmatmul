import TraceFreeze
import TraceTable

/-! Bound the full register archive, including all clear commands.
This step works before filtering by the output gate budget. -/
namespace ThinMatmul.Cascade.Compile
open BudgetTransfer ShortListScale WordRAM.Flat
variable {n q d N a b u v h w L D m C : ℕ} {ρ A : ℝ}

def Writes (g : Reader n L ρ A) :=
  ∀ q (large : Φ n ≤ q) u v (room : q ≤ u*v),
    let B := ((g q large).batch u v room).val
    stored B.first ∧ stored B.right ∧ stored B.decode

def disk (D N : ℕ) : ℕ → ℕ
  | 0 => 1+N+N
  | d+1 => N+N+space (limit D N) + disk D N d

def FitsDisk (D : ℕ) (t : Runtime d) :=
  ∀ {m N a b : ℕ} {xs : List Entry} {p : Output a b d}, xs ∈ trials d m → 2^d*m ≤ N →
    a ≤ N → b ≤ N → t a b xs = some p → (extract p.plan).size ≤ disk D N d

theorem disk_start (D : ℕ) : FitsDisk D empty := by
  intro m N a b xs p _ _ ha hb eq
  have e : Output.zero a b = p := Option.some.inj eq
  subst p
  change 1+a+b ≤ 1+N+N
  omega

theorem disk_next (deg : Degree n L A D) (g : Reader n L ρ A)
    (lo : 0 ≤ ρ) (hi : ρ ≤ 1) (pos : 0 ≤ A) (write : Writes g)
    {f : Runtime d} (prev : FitsDisk D f) : FitsDisk D (extend g f) := by
  intro m N a b xs p hit large ha hb eq
  obtain ⟨q,u,v,h,w,rest,rfl,pq,pu,pv,ph,pw,mem,amp⟩ := unroll hit large
  simp only [extend] at eq
  split at eq
  · next many =>
    split at eq
    · next good =>
      obtain ⟨v₀,hv₀,rfl⟩ := Option.map_eq_some_iff.mp eq
      have bound := prev mem amp ph pw hv₀
      obtain ⟨_,⟨x,y⟩,⟨i,j,k⟩,⟨e,t⟩,r,s,z⟩ := small deg (g q many) lo hi pos many pq pu pv good.1
      have copies := ((g q many).dimensions deg lo hi pq).1.trans
        (show N^D ≤ limit D N from Nat.pow_le_pow_right ((Nat.two_pow_pos _).trans_le pq) (by omega))
      have fr := footprint (B:=((g q many).batch u v good.1).val)
        (write _ many u v good.1) copies i j k t e x y r s z
      rw [disk]
      exact Nat.add_le_add (Nat.add_le_add (Nat.add_le_add ha hb) fr) bound
    · contradiction
  · contradiction

end ThinMatmul.Cascade.Compile
