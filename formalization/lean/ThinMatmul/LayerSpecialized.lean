import ThinMatmul.LayerInitialFinish
import ThinMatmul.MultiRegularPlan
import ThinMatmul.PopulationInteger

/-!
# Restoring the reserved digits of a scheduled plan

The capacity before restoring copies bounds each pass separately.
The implemented trace uses at most twice the restored initial volume
in slots. The last two passes cost one block of reserved digits each.
-/

namespace ThinMatmul
open Lean.Grind Std ThinMatmul.Gains ThinMatmul.Population
universe u v
variable {n g : Nat}

namespace Layer.Chain
variable {E : Type u} [Field E] {I J : Type} {t N P W W' : Nat}

theorem wider (c : Chain E I J) (a : c.Fits t N P W) (le : W ≤ W') :
    c.Fits t N P W' := by
  induction c with
  | start => exact True.intro
  | route _ _ ih => exact ih a
  | next _ _ ih =>
    rw [Fits] at a
    exact ⟨ih a.1,a.2.1,Nat.le_trans a.2.2.1 le,a.2.2.2⟩

end Layer.Chain

namespace MultiState.SpecializedPlan
variable {K : Type} [Field K] {A : Type v} [Field A] [LE A] [LT A] [LawfulOrderLT A]
  [IsLinearOrder A] [OrderedRing A]

def buffer (n : Nat) := 2*(reserved n*capacity n)

theorem buffer_bounds (L : Log A) (hn : 257 ≤ n) (hg : 2001 ≤ g) :
    massX n ≤ buffer n ∧ buffer n ≤ massX n * 2^(g*n^2*r n) := by
  obtain ⟨_,_,_,lo,hi⟩ := integer_volume L hn
  have vol : reserved n * capacity n = 2^(3*baseBits n+2*n^9) := initial_volume n
  have h : 0 < n^2*r n := Nat.mul_pos (Nat.pow_pos (by omega)) (mesh_size hn).1
  have gap : lossBits n + 1 ≤ g*n^2*r n := by
    have up := Nat.mul_le_mul_right (n^2*r n) hg
    rw [lossBits,Nat.mul_assoc 2000,Nat.mul_assoc g]
    omega
  rw [buffer,vol,Nat.mul_comm 2]
  refine ⟨Nat.le_trans hi (Nat.le_mul_of_pos_right _ (by decide)),?_⟩
  apply Nat.le_trans (Nat.mul_le_mul_right 2 lo)
  rw [Nat.mul_assoc,← Nat.pow_succ]
  exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by decide) gap)

theorem spare (hn : 257 ≤ n) (d : Nat) (_ : 0 < d) (hd : d ≤ n^8) :
    ((1+1)*(d*2))^d ≤ reserved n := by
  have nn : 4 ≤ n^4 := Nat.le_trans (by omega) (Nat.le_self_pow (by decide) _)
  have small := Nat.mul_le_mul_right (d*2) (show 1+1 ≤ n^4/4+1 by omega)
  apply Nat.le_trans (Nat.pow_le_pow_left small _)
  apply Nat.le_trans (Layer.reserve_large (by omega : 2 ≤ n) hd)
  rw [reserved_height,Nat.mul_comm 12, Nat.pow_mul]
  exact Nat.pow_le_pow_left (Nat.pow_le_pow_left (ell_lower n) _) _

theorem steps_bound (hn : 257 ≤ n) (hg : 2001 ≤ g) {j : Nat} (le : j ≤ 16*n*r n) :
    10*(j+2) ≤ g*n*r n := by
  have up := Nat.mul_le_mul_right (n*r n) hg
  have pos : 0 < n*r n := Nat.mul_pos (by omega) (mesh_size hn).1
  rw [Nat.mul_assoc 16] at le
  rw [Nat.mul_assoc g]
  omega

theorem implementation (p : SpecializedPlan K n) (L : Log A) (hn : 257 ≤ n) (hg : 2001 ≤ g)
    (a : Layer.Trace K (Copies.XIndex (finishDots n).copies (side n)) p.G.X)
    (small : a.Small (n^8) (2^(6*n)) (capacity n)) (count : a.count ≤ 16*n*r n)
    (eq : ∀ x j, j ∈ (p.G.tensor K).xs → a.eval x j =
      ScanCircuit.sumOn (Copies.schedule (finishDots n).copies (side n) (side n)).entries
        (fun i => (p.steps.run.thenDo (MultiTerminal.crop p.H p.hd p.hx p.hz p.hk p.pos)).maps.left
          i j * x i)) :
    Nonempty (Implementation (MultiTerminal.repeatCopies (reserved n) p.plan.solve) n g (r n) 2) := by
  obtain ⟨hc,hs,_,_,_⟩ := integer_volume L hn
  have hp : 0 < (finishDots n).copies := by
    unfold Population.copies at hc
    exact Nat.pos_of_mul_pos_left hc
  have hr : 0 < reserved n := Nat.pow_pos (by decide)
  have live : 0 < p.G.copies ∧ 0 < p.G.xy ∧ 0 < p.G.zx := by
    rw [p.init.1,p.init.2.1,p.init.2.2.2]
    exact ⟨Nat.pow_pos (by decide),Nat.pow_pos (by decide),Nat.pow_pos (by decide)⟩
  have volume : p.G.copies * (p.G.xy * p.G.zx) * (2^n)^p.s ≤ capacity n := by
    rw [p.init.1,p.init.2.1,p.init.2.2.2,p.length,← Nat.mul_assoc]
    exact Nat.le_refl _
  let input : Copies.XIndex (finishDots n).copies (side n) := (⟨0,hp⟩,⟨0,hs⟩,⟨0,hs⟩)
  have fan : 2^n ≤ 2^(6*n) := Nat.pow_le_pow_right (by decide) (by omega)
  obtain ⟨c,len,good,id⟩ := Layer.Initial.finish p.G p.H p.q p.distinct p.large p.steps
    p.hd p.hx p.hz p.hk p.pos live (Nat.pow_pos (by decide)) (n^8) p.length a p.allX
    input (Nat.pow_pos (by omega)) (Nat.le_refl _) fan volume small eq
  obtain ⟨store,space⟩ := buffer_bounds L hn hg
  have snug := c.fits_of_small good (spare hn) (by decide)
    (N := buffer n) (by rw [Nat.one_mul]; exact Nat.le_refl _)
  refine Layer.Chain.implementation p.plan.solve c
    (N := buffer n) (P := 2^(6*n)) ⟨⟨hr,hp,hs⟩,store,space,?_,?_,?_⟩ id
  · exact Nat.pow_le_pow_right (by decide) (Nat.mul_le_mul_right _ (by omega))
  · exact Nat.le_trans (Nat.le_of_eq (congrArg (10*·) len)) (steps_bound hn hg count)
  · exact c.wider snug (by omega)

end MultiState.SpecializedPlan
end ThinMatmul
