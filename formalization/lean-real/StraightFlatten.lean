import TiltBoundaryRank
import StraightPermute
import RankLower
import RamAmplify

/-! An integer circuit recovers each output matrix unit. Permuting its
legs gives all three flattening bounds on the product count. -/
namespace ThinMatmul.Straight
open Cascade
variable {a b c : ℕ} {P : MM a b c}

theorem output_rank (ok : P.Correct) (hb : 0 < b) : a*c ≤ P.products := by
  classical
  obtain ⟨T,s,_,hs,X,Y,Z,h⟩ := decompose ℚ ok
  let L : (Fin s.entries.length → ℚ) →ₗ[ℚ] (Grid a c → ℚ) :=
    { toFun := fun u k => ∑ i, Z k (s.entries.get i) * u i
      map_add' := by intro x y; ext; simp [mul_add,Finset.sum_add_distrib]
      map_smul' := by
        intro u x
        funext k
        simp only [Pi.smul_apply,smul_eq_mul,RingHom.id_apply,Finset.mul_sum]
        exact Finset.sum_congr rfl fun _ _ => by ring }
  let j : Fin b := ⟨0,hb⟩
  let code := fun (o : Grid a c) (i : Fin s.entries.length) =>
    X (o.1,j) (s.entries.get i) * Y (j,o.2) (s.entries.get i)
  have unit (o k : Grid a c) : L (code o) k = if o=k then 1 else 0 := by
    let f := fun t => Z k t * (X (o.1,j) t * Y (j,o.2) t)
    have q : (s.entries.map f).sum = if o=k then 1 else 0 := by
      exact (h (o.1,j) (j,o.2) k).trans (by simp [Prod.ext_iff])
    have w : List.ofFn (f ∘ s.entries.get) = s.entries.map f := by
      rw [← List.map_ofFn,show List.ofFn s.entries.get = s.entries from List.ofFn_getElem]
    rw [← w,List.sum_ofFn] at q
    exact q
  have onto : Function.Surjective L := by
    intro z
    refine ⟨∑ i, z i • code i,?_⟩
    funext k
    simp [map_sum,Finset.sum_apply,unit]
  rw [← hs]
  simpa only [Module.finrank_fintype_fun_eq_card,Grid,Fintype.card_prod,Fintype.card_fin,Schedule.size]
    using LinearMap.finrank_le_finrank_of_surjective onto

theorem all_areas (ok : P.Correct) (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) :
    WordRAM.area a b c ≤ P.products := by
  obtain ⟨Q,v,eq,_⟩ := Bilinear.transpose ok
  obtain ⟨T,w,et,_⟩ := Bilinear.permute (i:=b) (j:=a) (k:=c) ok (List.Perm.swap a b [c])
  exact max_le (max_le ((output_rank v hc).trans_eq eq)
    ((output_rank w ha).trans_eq et)) (output_rank ok hb)

end ThinMatmul.Straight
