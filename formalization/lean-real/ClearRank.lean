import IntegralPackedChain

/-! Clear a finite decomposition directly. This proof is for rank.
It uses no cost model for the evaluation of its three linear maps. -/
namespace ThinMatmul.IntegralAlgebra
open IntegralList MultiTensor IntegralLayers ScanCircuit
open GroupedCopies StoppedList
attribute [local instance] Lean.Grind.Semiring.natCast
noncomputable section
variable {m I x y k : ℕ} {α : Type}
local instance : DecidableEq (Target I x y k).X :=
  inferInstanceAs (DecidableEq (Input I x y))

private theorem finite (hm : 0 < m) [Fintype α] (f : α → K hm) :
    ∃ (e : ℕ) (a : α → E m), ∀ i,
      (extension hm).h.map (a i) = f i * (extension hm).h.map ((m:E m)^e) := by
  classical
  have all (i : α) : ∃ (e : ℕ) (a : E m),
      f i * (extension hm).h.map ((m:E m)^e) = (extension hm).h.map a :=
    numerator _ (regular (tower m).D hm) (f i)
  choose e a ok using all
  let b := Finset.univ.sup e
  refine ⟨b,fun i => a i * (m:E m)^(b-e i),fun i => ?_⟩
  have le : e i ≤ b := Finset.le_sup (Finset.mem_univ i)
  rw [(extension hm).h.mul,← ok i,Lean.Grind.Semiring.mul_assoc,← (extension hm).h.mul,
    ← Lean.Grind.Semiring.pow_add,Nat.add_sub_of_le le]

private theorem triple {R S : Type} [Lean.Grind.CommRing R] [Lean.Grind.CommRing S]
    (f : Copies.Hom R S) (l : List α)
    (p q r : R) (a b c : α → R) (u v w : α → S)
    (ha : ∀ i, f.map (a i) = u i * f.map p)
    (hb : ∀ i, f.map (b i) = v i * f.map q)
    (hc : ∀ i, f.map (c i) = w i * f.map r) :
    f.map (sumOn l fun i => c i * (a i * b i)) =
      f.map (p*q*r) * sumOn l (fun i => u i * v i * w i) := by
  induction l with
  | nil => rw [sumOn_nil,sumOn_nil,f.zero,Lean.Grind.Semiring.mul_zero]
  | cons i l ih =>
    rw [sumOn_cons,sumOn_cons,f.add,f.mul,f.mul,ih,hc,ha,hb,Lean.Grind.Semiring.left_distrib,
      f.mul,f.mul]
    apply congrArg (· + _)
    grind

theorem clear_rank (hm : 0 < m)
    (R : Rank (OuterBlocks.simultaneous (K hm) I x y k)) :
    ∃ G : Cleared.{0} (Target I x y k) m, G.products = R.terms ∧ G.extra = R.terms := by
  let a := fun t : Fin R.terms × Input I x y => R.formula.maps.left t.2 (R.wires.get t.1)
  let b := fun t : Fin R.terms × Input I y k => R.formula.maps.right t.2 (R.wires.get t.1)
  let c := fun t : Fin R.terms × Input I x k => R.formula.maps.out t.2 (R.wires.get t.1)
  obtain ⟨e,A,hA⟩ := finite hm a
  obtain ⟨g,B,hB⟩ := finite hm b
  obtain ⟨h,C,hC⟩ := finite hm c
  let F : ListForm (E m) (Target I x y k) R.terms R.terms :=
    ⟨fun t i => A (t,i),Sum.inr,fun t j => B (t,j),fun t o => C (t,o)⟩
  suffices F.multiple (tower m).D.embed ((m^(e+g+h):ℕ):ℤ) from
    ⟨package hm F this,rfl,rfl⟩
  intro i _ j _ o _
  let f := (extension hm).h
  have eq := PackedFourier.contract (hom hm) R (fun t => (t,t,t)) i j o
    (fun t => a (t,i)) (fun t => b (t,j)) (fun t => c (t,o))
    (fun t => rfl) (fun t => rfl) (fun t => rfl)
  unfold contraction GradedExpansion.Plan.sumOn at eq
  rw [List.map_map] at eq
  have t := triple f (List.finRange R.terms) _ _ _
    (fun w => A (w,i)) (fun w => B (w,j)) (fun w => C (w,o))
    (fun w => a (w,i)) (fun w => b (w,j)) (fun w => c (w,o))
    (fun w => hA (w,i)) (fun w => hB (w,j)) (fun w => hC (w,o))
  have law : f.map (F.coeff i j o) =
      f.map ((m:E m)^e*(m:E m)^g*(m:E m)^h) * f.map ((tower m).D.embed
        ((Target I x y k).coeff i j o)) :=
    t.trans (congrArg (f.map _ * ·) eq)
  apply (extension hm).inj
  rw [(tower m).D.mul,Nat.cast_pow,(tower m).D.embed_pow,(tower m).D.embed_nat,
    Lean.Grind.Semiring.pow_add,Lean.Grind.Semiring.pow_add,(extension hm).h.mul]
  exact law

end
end ThinMatmul.IntegralAlgebra
