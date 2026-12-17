import TraceNext
namespace ThinMatmul.Cascade.Compile
variable {d N n m q u v h w : ℕ} {X Y Z : Type}

theorem cross_inv {z : Z} {l : List X} {r : List Y} {f : X → Y → Z}
    (hz : z ∈ cross l r f) : ∃ x ∈ l, ∃ y ∈ r, f x y = z := by
  obtain ⟨x,hx,h⟩ := List.mem_flatMap.mp hz
  exact ⟨x,hx,List.mem_map.mp h⟩

theorem entry (hit : (q,u,v,h,w) ∈ choices m) :
    2^q ≤ m ∧ u ≤ m ∧ v ≤ m ∧ h ≤ m ∧ w ≤ m := by
  obtain ⟨a,ha,t,ht,e⟩ := cross_inv hit
  cases e
  obtain ⟨_,hu,t,ht,e⟩ := cross_inv ht
  cases e
  obtain ⟨_,hv,t,ht,e⟩ := cross_inv ht
  cases e
  obtain ⟨_,hh,_,hw,e⟩ := cross_inv ht
  cases e
  simp only [List.mem_range,Nat.lt_succ_iff] at hu hv hh hw
  exact ⟨of_decide_eq_true (List.mem_filter.mp ha).2,hu,hv,hh,hw⟩

theorem unroll {xs : List Entry} (hit : xs ∈ trials (d+1) m) (large : 2^(d+1)*m ≤ N) :
    ∃ q u v h w rest, xs = (q,u,v,h,w)::rest ∧
      2^q ≤ N ∧ u ≤ N ∧ v ≤ N ∧ h ≤ N ∧ w ≤ N ∧
      rest ∈ trials d (2*m) ∧ 2^d*(2*m) ≤ N := by
  rw [trials] at hit
  obtain ⟨⟨q,u,v,h,w⟩,e,x,hx,rfl⟩ := cross_inv hit
  have amp : 2^d*(2*m) ≤ N := by rw [← mul_assoc,← pow_succ]; exact large
  have more : 2*m ≤ N := (Nat.le_mul_of_pos_left _ (Nat.two_pow_pos _)).trans amp
  obtain ⟨p,b,c,i,j⟩ := entry e
  exact ⟨q,u,v,h,w,x,rfl,p.trans more,b.trans more,c.trans more,i.trans more,j.trans more,hx,amp⟩

end ThinMatmul.Cascade.Compile
