import ThinMatmul.BoundedBank
import ThinMatmul.WeightedScanCode

/-! Compile a recursive erasure-repair plan to a network using only
additions and subtractions. The dense coefficients exported to weighted
scans come from this very plan. A failed mask may return the zero vector. -/
namespace ThinMatmul.PlainPacket
open Lean.Grind Transpose GroupedRect PacketPeeling PacketRecovery RecursivePacket
universe u
variable {K : Type u} [CommRing K] {R T U I J L : Type} {w d D k : Nat}

def Clean (gs : List (Gate K R)) := ∀ c i, Gate.scale c i ∉ gs

def subtract (K : Type u) : Network K Bool Unit where
  Reg := Bool
  eqReg := inferInstance
  regs := Schedule.bits
  distinct := by decide
  inputs := Schedule.bits
  outputs := Dense.one
  inDistinct := by decide
  outDistinct := by simp [Dense.one]
  input := id
  output _ := false
  gates := [.sub false true]

theorem subtract_eval (X : Bool → K) : (subtract K).eval X () = X false - X true := by
  change (0 + X false) - (0 + X true) = _
  rw [AddCommMonoid.zero_add,AddCommMonoid.zero_add]

def Builds (A : Bank K U) (cost : Nat) (P : Bank K U → Prop) :=
  ∃ B : Bank K U, B.N.cost ≤ A.N.cost + cost ∧ A.Keeps B ∧
    (Clean A.N.gates → Clean B.N.gates) ∧ P B

theorem sub (A : Bank K U) (a b : (U → K) → K)
    (ha : A.Has a) (hb : A.Has b) :
    Builds A 3 (fun B => B.Has (fun X => a X - b X)) := by
  obtain ⟨i,hi⟩ := ha
  obtain ⟨j,hj⟩ := hb
  obtain ⟨z,hz⟩ := A.zero
  let f := fun t : Bool => if t then j else i
  let B : Bank K U := ⟨_,Bank.graft A.N (subtract K) f,⟨.inl z,fun x =>
    (Bank.old ..).trans (hz x)⟩⟩
  refine ⟨B,Nat.le_of_eq (Bank.graft_cost ..),?_,?_,.inr (),?_⟩
  · rintro g ⟨o,ho⟩
    exact ⟨.inl o,fun x => (Bank.old ..).trans (ho x)⟩
  · intro clean
    exact BoundedBank.link (ok := fun _ => False) (Bank.ports A.N (subtract K).inputs (subtract K).inDistinct f)
      (subtract K) clean (by intro c i h; exact nomatch List.mem_singleton.mp h)
  · intro x
    refine (Bank.fresh A.N (subtract K) f x ()).trans ?_
    simp [subtract_eval,f,hi,hj]

theorem subtract_list (A : Bank K U) (a : (U → K) → K) (X : (U → K) → I → K)
    (ha : A.Has a) (hx : ∀ i, A.Has (fun x => X x i)) (l : List I) :
    Builds A (3*l.length) (fun B => B.Has (fun x => a x - (l.map (X x)).sum)) := by
  induction l with
  | nil =>
    refine ⟨A,Nat.le_add_right ..,A.self,id,?_⟩
    simpa [AddCommGroup.sub_eq_add_neg,AddCommGroup.neg_zero,AddCommMonoid.add_zero] using ha
  | cons i l ih =>
    obtain ⟨B,hb,ab,cb,y⟩ := ih
    obtain ⟨E,he,be,ce,out⟩ := sub B _ _ y (ab _ (hx i))
    refine ⟨E,by rw [List.length_cons]; omega,Bank.thenKeep ab be,ce ∘ cb,?_⟩
    have eq : (fun x => a x - (l.map (X x)).sum - X x i) =
        (fun x => a x - ((i::l).map (X x)).sum) := by
      funext x
      rw [List.map_cons,List.sum_cons]
      grind
    rw [← eq]
    exact out

end ThinMatmul.PlainPacket

namespace ThinMatmul.PlainPacket
open Lean.Grind Transpose GroupedRect PacketPeeling PacketRecovery RecursivePacket
universe u
variable {K : Type u} [CommRing K] {U I J : Type} {w d D k : Nat}

theorem run [DecidableEq I] (A : Bank K U) (steps : List (Repair I J))
    (X : (U → K) → I → K) (Z : (U → K) → J → K)
    (hx : ∀ i, A.Has (fun x => X x i)) (hz : ∀ j, A.Has (fun x => Z x j)) :
    Builds A (3*work steps) (fun B => ∀ i, B.Has (fun x =>
      PacketPeeling.run (Z x) steps (X x) i)) := by
  induction steps generalizing A X with
  | nil => exact ⟨A,Nat.le_add_right ..,A.self,id,hx⟩
  | cons r steps ih =>
    let Y := fun x => update (X x) r.dst (Z x r.check - (r.sources.map (X x)).sum)
    obtain ⟨B,hb,ab,cb,v⟩ := subtract_list A _ X (hz r.check) hx r.sources
    have hy (i : I) : B.Has (fun x => Y x i) := by
      by_cases hit : i = r.dst
      · simp only [Y,update,hit,↓reduceIte]; exact v
      · simp only [Y,update,hit,↓reduceIte]; exact ab _ (hx i)
    obtain ⟨E,he,be,ce,out⟩ := ih B Y hy (fun j => ab _ (hz j))
    refine ⟨E,?_,Bank.thenKeep ab be,ce ∘ cb,out⟩
    rw [work,List.map_cons,List.sum_cons]
    unfold work at he
    omega

theorem plan (A : Bank K U) (p : Plan w) (X : (U → K) → Fin (4*w) → K)
    (hx : ∀ i, A.Has (fun x => X x i)) :
    Builds A (3*p.cost) (fun B => ∀ i, B.Has (fun x => p.eval (X x) i)) := by
  induction p generalizing A with
  | one => exact ⟨A,Nat.le_add_right ..,A.self,id,fun _ => hx 0⟩
  | @join n py inner px ih =>
    let y := fun x => PacketPeeling.run (X x ∘ last) py (X x ∘ middle)
    obtain ⟨B,hb,ab,cb,hy⟩ := run A py (fun x => X x ∘ middle) (fun x => X x ∘ last)
      (fun i => hx _) (fun i => hx _)
    obtain ⟨E,he,be,ce,hz⟩ := ih B y hy
    obtain ⟨F,hf,ef,cf,out⟩ := run E px (fun x => X x ∘ first) (fun x => inner.eval (y x))
      (fun i => be _ (ab _ (hx (first i)))) hz
    exact ⟨F,by rw [Plan.cost]; omega,Bank.thenKeep (Bank.thenKeep ab be) ef,
      cf ∘ ce ∘ cb,out⟩

theorem repair (p : Plan w) (pick : Fin (4*w) → Symbol d D) (good : Nat → Bool) :
    ∃ N : Network K (Symbol d D) (Fin w), Clean N.gates ∧
      N.cost ≤ (symbols d D).size+3*p.cost ∧
      ∀ x, N.eval x = decode (p.coefficients pick) good x := by
  let A := Bank.start K (symbols d D) (symbols_nodup d D)
  have ins (i : Fin (4*w)) : A.Has (fun x => (masked good x ∘ pick) i) := by
    by_cases live : good (pick i).1.val = true
    · simp only [Function.comp_apply,masked,live,↓reduceIte]
      exact Bank.initial K _ _ _
    · simp only [Function.comp_apply,masked,live]
      exact A.nil
  obtain ⟨B,hb,_,clean,out⟩ := plan A p (fun x => masked good x ∘ pick) ins
  let N := Bank.ports B.N (Schedule.fin w) (List.nodup_finRange _)
    (fun i => Classical.choose (out i))
  refine ⟨N,clean (fun _ _ => List.not_mem_nil),hb,?_⟩
  intro x
  rw [Plan.decode_eval]
  exact funext fun i => Classical.choose_spec (out i) x

theorem zero (good : Nat → Bool) :
    ∃ N : Network K (Symbol d D) (Fin w), Clean N.gates ∧
      N.cost = (symbols d D).size ∧ ∀ x, N.eval x = decode (fun _ _ => 0) good x := by
  let A := Bank.start K (symbols d D) (symbols_nodup d D)
  obtain ⟨z,hz⟩ := A.zero
  refine ⟨Bank.ports A.N (Schedule.fin w) (List.nodup_finRange _) (fun _ => z),
    fun _ _ => List.not_mem_nil,rfl,?_⟩
  intro x
  funext i
  rw [decode_pairing]
  refine (hz x).trans ?_
  change 0 = ScanCircuit.sumOn (symbols d D).entries (fun s => (0 : K)*masked good x s)
  simp [Semiring.zero_mul,ScanCircuit.sumOn_zero]

end ThinMatmul.PlainPacket

namespace ThinMatmul.PlainPacket
open Lean.Grind Std Transpose PacketRecovery RecursivePacket
open WeightedScan (threshold_exists packet_size)
attribute [local instance] Semiring.natCast
universe u v
variable {A : Type v} [CommRing A] [LE A] [LT A] [LawfulOrderLT A] [IsLinearOrder A]
  [OrderedRing A] {K : Type u} [CommRing K] {γ R : A} {d : Nat}

/-- A fixed weighted code whose actual decoder circuits contain no
scalar multiplication. A single decoder is used on every input with
the same availability mask. -/
theorem sparse (pos : 0 < γ) (hγ : γ ≤ R) (hd : 0 < d) :
    ∃ c : WeightedScan.Code K γ R d, ∀ good : Nat → Bool,
      ∃ N : Network K (Symbol d c.D) (Fin c.w), Clean N.gates ∧
        N.cost ≤ (symbols d c.D).size + 288*c.w ∧
        N.cost ≤ 2*(symbols d c.D).size ∧
        ∀ x, N.eval x = decode (c.C good) good x := by
  obtain ⟨k,hk,fit,ok,minimal⟩ := threshold_exists pos hγ hd
  obtain ⟨hp,ample,size⟩ := packet_size pos hγ hk fit ok
  let D := ScanCost.cutoff (2304*d) k
  obtain ⟨w,c,sample,hs,hw,ratio,small,_,cost,_,plans⟩ :=
    RecursivePacket.packet_code.{u} MarkedRows.graphs hk fit ample
  have space : 2304*w ≤ (symbols d D).size := by
    rw [symbols,Schedule.size_pair,Schedule.size_fin,Schedule.size_fin,Nat.mul_comm d]
    exact Nat.le_trans (Nat.mul_le_mul_left _ small)
      (Nat.le_trans ample (Nat.mul_le_mul_left _ fit))
  have make (good : Nat → Bool) :
      ∃ C : Decoder K w d D, (k ≤ (List.range d).countP good →
        LeftInverse (c.sampled sample hs) C good) ∧
        ∃ N : Network K (Symbol d D) (Fin w), Clean N.gates ∧
          N.cost ≤ (symbols d D).size + 288*w ∧ N.cost ≤ 2*(symbols d D).size ∧
          ∀ x, N.eval x = decode C good x := by
    by_cases enough : k ≤ (List.range d).countP good
    · obtain ⟨p,pick,hp,recovers⟩ := plans good enough
      obtain ⟨N,clean,price,eval⟩ := repair (K := K) p pick good
      change N.cost ≤ (symbols d D).size + 3*p.cost at price
      refine ⟨p.coefficients pick,?_,N,clean,by omega,by omega,eval⟩
      intro _ x j
      rw [Plan.decode_eval,Code.sampled_eval]
      apply congrFun _ j
      apply recovers
      intro s live
      simp [masked,live]
    · obtain ⟨N,clean,price,eval⟩ := zero (K := K) (d := d) (D := D) (w := w) good
      exact ⟨fun _ _ => 0,fun h => False.elim (enough h),N,clean,by omega,by omega,eval⟩
  exact ⟨⟨w,D,c.sampled sample hs,fun good => Classical.choose (make good),hw,ratio,
    small,hp,size,by omega,fun good hh =>
      (Classical.choose_spec (make good)).1 (minimal _ hh)⟩,
    fun good => (Classical.choose_spec (make good)).2⟩

theorem plain (pos : 0 < γ) (hγ : γ ≤ R) (hd : 0 < d) :
    ∃ c : WeightedScan.Code K γ R d, ∀ good : Nat → Bool,
      ∃ N : Network K (Symbol d c.D) (Fin c.w), (∀ a i, Gate.scale a i ∉ N.gates) ∧
        N.cost ≤ 2*(c.w*(symbols d c.D).size*2) ∧
        ∀ x, N.eval x = decode (c.C good) good x := by
  obtain ⟨c,ready⟩ := sparse (K := K) pos hγ hd
  refine ⟨c,fun good => ?_⟩
  obtain ⟨N,clean,_,price,eval⟩ := ready good
  have := Nat.le_mul_of_pos_left (symbols d c.D).size c.pos
  exact ⟨N,clean,by omega,eval⟩

theorem construct (ok : K → Prop) (pos : 0 < γ) (hγ : γ ≤ R) (hd : 0 < d) :
    ∃ c : WeightedScan.Code K γ R d, ∀ good : Nat → Bool,
      ∃ N : Network K (Symbol d c.D) (Fin c.w), BoundedBank.Allowed ok N.gates ∧
        N.cost ≤ 2*(c.w*(symbols d c.D).size*2) ∧
        ∀ x, N.eval x = decode (c.C good) good x := by
  obtain ⟨c,ready⟩ := plain (K := K) pos hγ hd
  refine ⟨c,fun good => ?_⟩
  obtain ⟨N,clean,price,eval⟩ := ready good
  exact ⟨N,fun a i h => False.elim (clean a i h),price,eval⟩

end ThinMatmul.PlainPacket
