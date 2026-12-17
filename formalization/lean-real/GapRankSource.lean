import RamIntegerSource

/-! Keep the integer product budget when issuing the script. The
source has no tables. The cost here is the charged search, before
the final crop and transposition. -/
set_option autoImplicit false
set_option maxHeartbeats 1200000
set_option maxRecDepth 6800
namespace ThinMatmul.WordRAM
open Real Cascade Filter BudgetTransfer
universe u v w
variable {δ ε ρ x : ℝ} {a b c m : ℕ}

def IntegerSource.ranked (s : IntegerSource) (a b c : ℕ) : Option (Offer a b c) :=
  (s.valid.search a c b (s.rate*(a*c)) (ThinRank.limit s.rate s.scale (a*c))).1.map
    fun p => ⟨_,p.val.plan,p.property.1⟩

noncomputable def IntegerSource.searchFee (s : IntegerSource) (a b c : ℕ) :=
  s.valid.bill a c b (s.rate*(a*c)) (ThinRank.limit s.rate s.scale (a*c))

theorem Graded.ranked_eq (s : Graded) : s.parameters.ranked = s.ranked := rfl

theorem Graded.searchFee_eq (s : Graded) : s.parameters.searchFee = s.rankedFee := by
  obtain ⟨M,rate,F,guard,⟨n,t,L,c,h⟩⟩ := s
  subst M
  rfl

theorem Offer.counts (z : Offer a b c) (ok : z.Good m) :
    z.middle.run.P.Correct ∧ z.middle.run.P.products = z.script.emit.P.products ∧
    z.middle.run.P.work ≤ (1+2*m)*(a*c) := by
  have h := z.middle.checked
  have y := ok.2.2
  have f := Nat.mul_le_mul_left a ok.2.1
  refine ⟨h.1,rfl,h.2.trans ?_⟩
  rw [middle,Design.middle_cost,add_mul,one_mul,mul_assoc]
  omega

theorem ranked_source (hd : 0 < δ) (hs : δ ≤ 1/2) :
    ∃ (k : ℕ) (R K : ℝ), 1 ≤ R ∧ 1 ≤ K ∧ ∀ ε : ℝ, 0 < ε → ε ≤ 1 →
      ∃ (s : IntegerSource) (Y : ℝ),
        ∀ a b c : ℕ, 0 < a → 0 < b → 0 < c → ∀ ρ x : ℝ,
          δ ≤ ρ → ρ ≤ 1-δ → 0 ≤ x → Y ≤ x →
          2*(1-ρ)*x = lg a → 2*ρ*x = lg c → lg b ≤ (κ ρ-ε)*x →
          let C := (2:ℝ)^(R*penalty ε)
          ∃ z, s.ranked a b c = some z ∧ s.searchFee a b c ≤ (a*c+2)^k ∧
            let P := z.middle.run.P
            P.Correct ∧ Works.{u,v,w} P ∧ (P.work:ℝ) ≤ a*c*C ∧
              (P.products:ℝ) ≤ a*c*(1+4*C*(2:ℝ)^(-(ε^3/K*x))) := by
  obtain ⟨k,R,K,r,g,all⟩ := paired_gap hd hs
  refine ⟨k,R,K,r,g,?_⟩
  intro ε he hu
  obtain ⟨s,Y,ready,bound⟩ := all ε he hu
  refine ⟨s.parameters,Y,?_⟩
  intro a b c ha hb hc ρ x lo hi hx big e f fit
  obtain ⟨z,hit,ok,fee,rank⟩ := (ready a b c ha hb hc ρ x lo hi hx big e f fit).2
  obtain ⟨valid,count,total⟩ := z.counts ok
  rw [s.ranked_eq,s.searchFee_eq]
  refine ⟨z,hit,fee,valid,works valid,?_,?_⟩
  · have upper := (Nat.cast_le (α:=ℝ)).mpr total
    rw [Nat.cast_mul,Nat.cast_mul,mul_comm] at upper
    exact upper.trans (mul_le_mul_of_nonneg_left bound (by positivity))
  · rw [count]
    refine rank.trans ?_
    have more : (s.rate:ℝ) ≤ (2:ℝ)^(R*penalty ε) :=
      le_trans (Nat.cast_le.mpr (by omega : s.rate ≤ 1+2*s.rate)) bound
    gcongr

end ThinMatmul.WordRAM
