import StraightDecoder
import ThinMatmul.MarkedRows

/-! Explicit packet coefficients for any surviving mask. All value
fields, including the decoder, are computable. -/
namespace ThinMatmul.Sampler.Greedy
open Lean.Grind RecursivePacket PacketRecovery PacketExpansion ScanCost
universe u
variable {w d D k a b : Nat} {K : Type u} [CommRing K]

section Decode
variable (sample : Nat → List (Fin (4*w))) (hs : ∀ p < d, (sample p).length = D)
    (hd : 0 < d) (hD : 0 < D)

def pickAt (good : Nat → Bool) (i : Fin (4*w)) :=
  ((symbols d D).entries.find? (fun s =>
    good s.1.val && decide (position sample hs s = i))).getD (⟨0,hd⟩,⟨0,hD⟩)

theorem picked (good : Nat → Bool) (i : Fin (4*w)) (live : i ∉ holes sample d good) :
    let y := pickAt sample hs hd hD good i
    good y.1.val = true ∧ position sample hs y = i := by
  unfold pickAt
  cases h : (symbols d D).entries.find? (fun s =>
      good s.1.val && decide (position sample hs s = i)) with
  | none =>
    obtain ⟨x,ok⟩ := pick_positions sample hs good hd hD
    exact False.elim (List.find?_eq_none.mp h _ ((symbols d D).covers (x i))
      (by simp [(ok i live).1,(ok i live).2]))
  | some j =>
    simpa using List.find?_some h

def decoder (c : Code w) (good : Nat → Bool) : Decoder K w d D :=
  (plan c (fun i => decide (i ∈ holes sample d good))).coefficients
    (pickAt sample hs hd hD good)

theorem threshold (c : Code w) (hits : Hits sample d k) :
    Threshold (c.sampled sample hs) (decoder (K:=K) sample hs hd hD c) k := by
  intro good enough x j
  let t := holes sample d good
  have few : 384*t.length < w := erasure_bound sample hits good enough
  have sub : t.Sublist (List.finRange (4*w)) := List.filter_sublist
  have ok := (plan_correct.{u} c (fun i => decide (i ∈ t))
    (by rw [count_sublist sub]; exact few)).2 (K:=K)
  rw [decoder,Plan.decode_eval,Code.sampled_eval]
  refine congrFun (ok x _ ?_) j
  intro i hi
  obtain ⟨live,whereAt⟩ := picked sample hs hd hD good i (by simpa [t] using hi)
  simp [Function.comp_def,masked,live,whereAt]

end Decode

def repeatFour (D : Nat) (_ : Nat) :=
  List.finRange (4*1) ++ List.replicate (D-4) (0 : Fin (4*1))

theorem repeat_ok (hk : 0 < k) (hD : 4 ≤ D) :
    (∀ p < d, (repeatFour D p).length = D) ∧ Hits (repeatFour D) d k := by
  constructor
  · intro _ _
    simp only [repeatFour,List.length_append,List.length_finRange,List.length_replicate]
    omega
  intro ps _ _ len ts _ hlen
  have t : ts.length = 1 := hlen
  obtain ⟨i,rfl⟩ := List.length_eq_one_iff.mp t
  obtain ⟨p,hp⟩ := List.length_pos_iff_exists_mem.mp (by omega : 0 < ps.length)
  exact ⟨p,hp,i,List.mem_cons_self,List.mem_append.mpr (.inl (List.mem_finRange _))⟩

structure Format (d D k : Nat) where
  w : Nat
  c : Code w
  sample : Nat → List (Fin (4*w))
  length : ∀ p < d, (sample p).length = D
  hits : Hits sample d k
  pos : 0 < w
  fit : d ≤ 8*w
  small : w ≤ d

def format (hk : 0 < k) (hk' : k ≤ d) (ample : 2304*d ≤ D*k) : Format d D k := by
  by_cases large : 4 ≤ d
  · let m := (d/4).log2
    have h : 2^m ≤ d/4 := Nat.log2_self_le (by omega)
    have t : d/4 < 2^(m+1) := Nat.lt_log2_self
    rw [Nat.pow_succ] at t
    have hw : 0 < 2^m := Nat.two_pow_pos _
    have v := packet_hits hw (by omega : 4*(2^m) ≤ d) hk hk' ample
    exact ⟨2^m,code m,packet _ _ _ _,v.1,v.2,hw,by omega,by omega⟩
  · have hD : 4 ≤ D := Nat.le_of_mul_le_mul_right
      (show 4*k ≤ D*k from Nat.le_trans (by omega) ample) hk
    have v := repeat_ok (d:=d) hk hD
    exact ⟨1,.one,repeatFour D,v.1,v.2,by decide,by omega,by omega⟩

def marked (K : Type u) [CommRing K] (ha : 0 < a) (hab : a ≤ b) (hd : 0 < d) :
    MarkedRows.Code K a b d := by
  have h := marked_parameters ha hab hd
  let f := format h.1 h.2.1 h.2.2.2.2
  exact ⟨f.w,cutoff (4608*b) a,f.c.sampled f.sample f.length,
    decoder _ f.length hd h.2.2.1 f.c,f.pos,f.fit,f.small,h.2.2.1,h.2.2.2.1,
    Nat.le_trans (f.c.sampled_cost _ _) (Nat.mul_le_mul_left _ f.small),
    threshold _ _ hd _ f.c f.hits⟩

end ThinMatmul.Sampler.Greedy
