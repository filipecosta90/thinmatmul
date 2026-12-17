import ThinMatmul.PlainPacket

/-! Preserve the register addresses while compiling a repair plan. Each
subtraction grafts a single two-input circuit and exposes its new port. -/
set_option autoImplicit false
namespace ThinMatmul.PlainPacket.Computed
open Lean.Grind Transpose GroupedRect PacketPeeling PacketRecovery RecursivePacket
universe u
variable {K : Type u} [CommRing K] {U I J : Type} {w d D : Nat}

def Has (A : Bank K U) (a : (U → K) → K) := {i : A.O // ∀ x, A.N.eval x i = a x}

def Keeps (A B : Bank K U) := ∀ a, Has A a → Has B a

def keep {A B C : Bank K U} (ab : Keeps A B) (bc : Keeps B C) : Keeps A C :=
  fun a h => bc a (ab a h)

structure Builds (A : Bank K U) (cost : Nat) (P : Bank K U → Type) where
  after : Bank K U
  bound : after.N.cost ≤ A.N.cost + cost
  old : Keeps A after
  clean : Clean A.N.gates → Clean after.N.gates
  out : P after

def sub (A : Bank K U) (a b : (U → K) → K)
    (ha : Has A a) (hb : Has A b) :
    Builds A 3 (fun B => Has B (fun X => a X - b X)) := by
  let f := fun t : Bool => if t then hb.val else ha.val
  let B : Bank K U := ⟨_,Bank.graft A.N (subtract K) f,by
    obtain ⟨z,hz⟩ := A.zero
    exact ⟨.inl z,fun x => (Bank.old ..).trans (hz x)⟩⟩
  refine ⟨B,Nat.le_of_eq (Bank.graft_cost ..),?_,?_,.inr (),?_⟩
  · intro g p
    exact ⟨.inl p.val,fun x => (Bank.old ..).trans (p.property x)⟩
  · intro clean
    exact BoundedBank.link (ok := fun _ => False)
      (Bank.ports A.N (subtract K).inputs (subtract K).inDistinct f)
      (subtract K) clean (by intro c i h; exact nomatch List.mem_singleton.mp h)
  · intro x
    refine (Bank.fresh A.N (subtract K) f x ()).trans ?_
    simp [subtract_eval,f,ha.property,hb.property]

def subtract_list (A : Bank K U) (a : (U → K) → K) (X : (U → K) → I → K)
    (ha : Has A a) (hx : ∀ i, Has A (fun x => X x i)) (l : List I) :
    Builds A (3*l.length) (fun B => Has B (fun x => a x - (l.map (X x)).sum)) := by
  match l with
  | [] =>
    refine ⟨A,Nat.le_add_right ..,fun _ h => h,id,ha.val,?_⟩
    simpa [AddCommGroup.sub_eq_add_neg,AddCommGroup.neg_zero,AddCommMonoid.add_zero] using ha.property
  | i::l =>
    obtain ⟨B,hb,ab,cb,y⟩ := subtract_list A a X ha hx l
    obtain ⟨E,he,be,ce,out⟩ := sub B _ _ y (ab _ (hx i))
    refine ⟨E,by rw [List.length_cons]; omega,keep ab be,ce ∘ cb,out.val,?_⟩
    intro x
    simp only [out.property,List.map_cons,List.sum_cons]
    grind

def run [DecidableEq I] (A : Bank K U) (steps : List (Repair I J))
    (X : (U → K) → I → K) (Z : (U → K) → J → K)
    (hx : ∀ i, Has A (fun x => X x i)) (hz : ∀ j, Has A (fun x => Z x j)) :
    Builds A (3*work steps) (fun B => ∀ i, Has B (fun x =>
      PacketPeeling.run (Z x) steps (X x) i)) := by
  match steps with
  | [] => exact ⟨A,Nat.le_add_right ..,fun _ h => h,id,hx⟩
  | r::steps =>
    let Y := fun x => update (X x) r.dst (Z x r.check - (r.sources.map (X x)).sum)
    obtain ⟨B,hb,ab,cb,v⟩ := subtract_list A _ X (hz r.check) hx r.sources
    let hy (i : I) : Has B (fun x => Y x i) := by
      by_cases hit : i = r.dst
      · exact ⟨v.val,fun x => by simpa only [Y,update,hit,↓reduceIte] using v.property x⟩
      · exact ⟨(ab _ (hx i)).val,fun x => by simpa only [Y,update,hit,↓reduceIte] using (ab _ (hx i)).property x⟩
    obtain ⟨E,he,be,ce,out⟩ := run B steps Y Z hy (fun j => ab _ (hz j))
    refine ⟨E,?_,keep ab be,ce ∘ cb,out⟩
    rw [work,List.map_cons,List.sum_cons]
    unfold work at he
    omega

def plan {w : Nat} (A : Bank K U) (p : Plan w) (X : (U → K) → Fin (4*w) → K)
    (hx : ∀ i, Has A (fun x => X x i)) :
    Builds A (3*p.cost) (fun B => ∀ i, Has B (fun x => p.eval (X x) i)) := by
  match w, p with
  | _, .one => exact ⟨A,Nat.le_add_right ..,fun _ h => h,id,fun _ => hx 0⟩
  | _, .join py inner px =>
    let y := fun x => PacketPeeling.run (X x ∘ last) py (X x ∘ middle)
    obtain ⟨B,hb,ab,cb,hy⟩ := run A py (fun x => X x ∘ middle) (fun x => X x ∘ last)
      (fun i => hx _) (fun i => hx _)
    obtain ⟨E,he,be,ce,hz⟩ := plan B inner y hy
    obtain ⟨F,hf,ef,cf,out⟩ := run E px (fun x => X x ∘ first) (fun x => inner.eval (y x))
      (fun i => be _ (ab _ (hx (first i)))) hz
    exact ⟨F,by rw [Plan.cost]; omega,keep (keep ab be) ef,cf ∘ ce ∘ cb,out⟩

def beginBank (K : Type u) [CommRing K] (d D : Nat) :=
  Bank.start K (symbols d D) (symbols_nodup d D)

theorem first_zero (x : Symbol d D → K) :
    (beginBank K d D).N.eval x (.inr ()) = 0 := by
  change scatter (fun i => Sum.inl (β := Unit) i) x (symbols d D).entries (.inr ()) = 0
  rw [scatter_at ((symbols d D).either Dense.one) (beginBank K d D).N.distinct]
  simp [MultiTensor.delta,Semiring.mul_zero,ScanCircuit.sumOn_zero]

theorem first_input (x : Symbol d D → K) (i : Symbol d D) :
    (beginBank K d D).N.eval x (.inl i) = x i := by
  change scatter (fun i => Sum.inl (β := Unit) i) x (symbols d D).entries (.inl i) = x i
  rw [scatter_at ((symbols d D).either Dense.one) (beginBank K d D).N.distinct]
  refine Eq.trans ?_ (MultiTensor.pick _ (symbols_nodup _ _) i ((symbols d D).covers _) x)
  apply MultiTensor.congr_sum
  intro j _
  rw [CommSemiring.mul_comm]
  simp [MultiTensor.delta]

def masked_input (good : Nat → Bool) (i : Symbol d D) :
    Has (beginBank K d D) (fun x => masked good x i) := by
  by_cases live : good i.1.val = true
  · exact ⟨.inl i, fun x => by simpa only [masked,live,↓reduceIte] using first_input x i⟩
  · exact ⟨.inr (), fun x => by simpa [masked,live] using first_zero x⟩

def repair (p : Plan w) (pick : Fin (4*w) → Symbol d D) (good : Nat → Bool) :
    {N : Network K (Symbol d D) (Fin w) // Clean N.gates ∧
      N.cost ≤ (symbols d D).size+3*p.cost ∧
      ∀ x, N.eval x = decode (p.coefficients pick) good x} := by
  let A := beginBank K d D
  obtain ⟨B,hb,_,clean,out⟩ := plan A p (fun x => masked good x ∘ pick)
    (fun i => masked_input good (pick i))
  let N := Bank.ports B.N (Schedule.fin w) (List.nodup_finRange _) (fun i => (out i).val)
  refine ⟨N,clean (fun _ _ => List.not_mem_nil),hb,?_⟩
  intro x
  rw [Plan.decode_eval]
  exact funext fun i => (out i).property x

def zero (good : Nat → Bool) :
    {N : Network K (Symbol d D) (Fin w) // Clean N.gates ∧
      N.cost = (symbols d D).size ∧ ∀ x, N.eval x = decode (fun _ _ => 0) good x} := by
  refine ⟨Bank.ports (beginBank K d D).N (Schedule.fin w) (List.nodup_finRange _)
    (fun _ => .inr ()), fun _ _ => List.not_mem_nil,rfl,?_⟩
  intro x
  funext i
  rw [decode_pairing]
  refine (first_zero x).trans ?_
  change 0 = ScanCircuit.sumOn (symbols d D).entries (fun s => (0 : K)*masked good x s)
  simp [Semiring.zero_mul,ScanCircuit.sumOn_zero]

end ThinMatmul.PlainPacket.Computed
