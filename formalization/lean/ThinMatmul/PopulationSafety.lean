import ThinMatmul.PopulationHistoryBounds

/-!
A regular history carries slot bounds forward and positivity
backwards. In particular the actual terminal dimensions certify
that every earlier batch has at least one complete group.
-/
namespace ThinMatmul.MultiState
open ThinMatmul.Population ThinMatmul.Interpolate ThinMatmul.BatchCanonical
universe u
variable {K : Type u} {s l t I U V W A a b c r p d m v n k L : Nat}
  {w : Labels l} {G H : Config s}

theorem RegularBatch.safe (π : Split s l t) (rest : Fin t → Shape)
    (reg : RegularBatch L n k l p a b c r d m v w) (hn : 2 ≤ n) (hk : k ≤ n)
    (live : (π.config (nextCopies I d m v) U (nextDot V p d v w) W (child a b c w) rest).Live)
    (bounds : (π.config I U V W (parent l a b r) rest).Within A) :
    SafeBatch L (2^(6*n)) A I U V W l p a b c r d m v rest := by
  obtain ⟨live',groups,dots⟩ := π.positive_parent rest reg live
  obtain ⟨_,u,_,z,_,pos⟩ := (π.live rest _).mp live'
  obtain ⟨x,y,q⟩ := (π.within_parent rest).mp bounds
  refine ⟨reg.mpos,reg.npos,reg.bpos,reg.cpos,u,z,groups,dots,pos,reg.length,
    ?_,?_,?_,x,y,q⟩
  · have e := Nat.mul_le_mul_right d hn
    have := reg.length
    have := reg.digits
    omega
  · have h : 2^n ≤ 2^(n+k) := Nat.pow_le_pow_right (by decide) (by omega)
    apply Nat.le_trans (Nat.le_trans reg.order (Nat.add_le_add_right h _))
    rw [← Nat.mul_two,← Nat.pow_succ]
    exact Nat.pow_le_pow_right (by decide) (by omega)
  · apply Nat.le_trans reg.split
    rw [show 4 = 2^2 by decide,← Nat.pow_add,← Nat.pow_mul]
    exact Nat.pow_le_pow_right (by decide) (by omega)

theorem History.regular_bounds (u : History K G H) (reg : u.Regular L n k)
    (hn : 2 ≤ n) (hk : k ≤ n) (A : Nat) :
    (H.Live → G.Live) ∧ (G.Within A → H.Within A) ∧
      (H.Live → G.Within A → u.Safe L (2^(6*n)) A) := by
  induction u with
  | stay => exact ⟨id,id,fun _ _ => trivial⟩
  | batch π rest hp size q distinct w selected =>
    exact ⟨fun h => (π.positive_parent rest reg h).1,π.bound_child rest size reg,
      RegularBatch.safe π rest reg hn hk⟩
  | turn f ih =>
    obtain ⟨a,b,c⟩ := ih reg
    rw [Config.live_turn,Config.live_turn,Config.within_turn,Config.within_turn]
    exact ⟨a,b,c⟩
  | reflect f ih =>
    obtain ⟨a,b,c⟩ := ih reg
    rw [Config.live_reflect,Config.live_reflect,Config.within_reflect,Config.within_reflect]
    exact ⟨a,b,c⟩
  | thenDo f g ih jh =>
    obtain ⟨a,b,c⟩ := ih reg.1
    obtain ⟨e,h,i⟩ := jh reg.2
    exact ⟨a ∘ e,h ∘ b,fun live bound => ⟨c (e live) bound,i live (b bound)⟩⟩

theorem History.safe_of_regular (u : History K G H) (reg : u.Regular L n k)
    (hn : 2 ≤ n) (hk : k ≤ n) (live : H.Live) (bound : G.Within A) :
    u.Safe L (2^(6*n)) A :=
  (u.regular_bounds reg hn hk A).2.2 live bound

end ThinMatmul.MultiState
