import StraightArray

namespace ThinMatmul.Straight.Add
open PacketPeeling RecursivePacket PacketRecovery ScanCost Sampler.Greedy PacketExpansion
variable {I O : Type} {w d : Nat}

def push (i j : I) : Add I (Option I) :=
  ⟨[(false, some (.inl i), some (.inl j))],
      fun o => o.elim (some (.inr 0)) (fun t => some (.inl t))⟩

def encode : {I : Type} → Adder O I → Add I O
  | _, .finish f => load f
  | _, .step i j t => (push i j).seq (encode t)

@[simp] theorem encode_size (c : Adder O I) : (encode c).gates.length = c.cost := by
  induction c with
  | finish _ => rfl
  | step i j t h => rw [encode,seq_size,h];rfl

theorem encode_eval (c : Adder O I) (x : Input I) : (encode c).eval x = c.eval x := by
  induction c with
  | finish f =>
    funext o
    rw [encode,load_eval,Adder.eval]
    dsimp only; cases f o <;> rfl
  | step i j t h =>
    funext o
    rw [encode,seq_eval,h,Adder.eval]
    have e : (push i j).eval x = Adder.push x (x i + x j) := by
      funext u; cases u <;> rfl
    rw [e]

section
variable [DecidableEq I] [DecidableEq O]

def patch (g : Repair I O) : Add (I ⊕ O) (I ⊕ O) :=
  let y := diff true (send (fun _ => Sum.inr g.check))
    ((totalCode g.sources).route Sum.inl id)
  ((send id).pair y).select fun u => if u = Sum.inl g.dst then .inr () else .inl u

def peel : List (Repair I O) → Add (I ⊕ O) I
  | [] => send Sum.inl
  | g::l => (patch g).seq (peel l)

@[simp] theorem peel_size (l : List (Repair I O)) : (peel l).gates.length = work l := by
  induction l with
  | nil => rfl
  | cons g l h =>
    simp only [peel,seq_size,patch,select_size,pair_size,send_size,diff_size,route_size,
      totalCode_size,Nat.zero_add,h,PacketPeeling.work,List.map_cons,List.sum_cons]

theorem peel_eval (l : List (Repair I O)) (x : Input I) (y : Input O) :
    (peel l).eval (Sum.elim x y) = PacketPeeling.run y l x := by
  induction l generalizing x with
  | nil => rfl
  | cons g l h =>
    have step : (patch g).eval (Sum.elim x y) = Sum.elim
        (update x g.dst (y g.check - (g.sources.map x).sum)) y := by
      funext i
      rcases i with i|j
      · simp only [patch,select_eval,pair_eval,Sum.inl.injEq,Sum.elim_inl,update]
        split <;> simp only [Sum.elim_inr,diff_eval,send_eval,route_eval,id_eq,totalCode_eval,
          ite_true,Sum.elim_inl] <;> rfl
      simp [patch,select_eval,pair_eval,send_eval]
    funext i
    rw [peel,seq_eval,step,h]
    rfl

end

def fixPacket : {w : Nat} → Plan w → Add (Fin (4*w)) (Fin w)
  | _, .one => send (fun _ => 0)
  | _, .join y p x =>
    let v := ((peel y).route (Sum.elim middle last) id).seq (fixPacket p)
    ((send first).pair v).seq (peel x)

@[simp] theorem fix_size (p : Plan w) : (fixPacket p).gates.length = p.cost := by
  induction p with
  | one => rfl
  | join y p x h =>
    simp only [fixPacket,seq_size,pair_size,route_size,h,send_size,peel_size,Nat.zero_add,Plan.cost]

theorem fix_eval (p : Plan w) (x : Input (Fin (4*w))) : (fixPacket p).eval x = p.eval x := by
  induction p with
  | one => rfl
  | join y p z h =>
    have t : ((peel y).route (Sum.elim middle last) id).eval x =
        PacketPeeling.run (x ∘ last) y (x ∘ middle) := by
      funext i
      rw [route_eval,show x ∘ Sum.elim middle last =
        Sum.elim (x ∘ middle) (x ∘ last) from funext (by rintro (_|_) <;> rfl),peel_eval]; rfl
    funext i
    rw [fixPacket,seq_eval]
    simp only [funext (pair_eval _ _ x),funext (seq_eval _ _ x),t,h,peel_eval]
    rfl

structure Coded (d : Nat) extends Sparse d where
  readBack : (Nat → Bool) → Add (Symbol d D) (Fin w)
  run : ∀ g x, (readBack g).eval x = PacketRecovery.decode (C g) g x
  smallRun : ∀ g, cutoff (1*d) (2*8) ≤ (List.range d).countP g →
    (readBack g).gates.length ≤ 96*w

def coded (hd : 0 < d) : Coded d := by
  have h := marked_parameters (by decide : 0 < 1) (by decide : 1 ≤ 8) hd
  let f := format h.1 h.2.1 h.2.2.2.2
  let t := fun g => holes f.sample d g
  let p := fun g => plan f.c (fun i => decide (i ∈ t g))
  let pick := pickAt f.sample f.length hd h.2.2.1
  let read := fun g : Nat → Bool => load (fun i => if g (pick g i).1.val then some (pick g i) else none)
  refine ⟨sparseCode hd,fun g => (read g).seq (fixPacket (p g)),?_,?_⟩
  · intro g x
    change Input (Symbol d (cutoff (4608*8) 1)) at x
    change ((read g).seq (fixPacket (p g))).eval x = decode ((p g).coefficients (pick g)) g x
    funext j
    rw [seq_eval,fix_eval,Plan.decode_eval]
    have eq : (read g).eval x = masked g x ∘ pick g := by
      funext i
      simp only [read,load_eval,Function.comp_apply,masked]
      split <;> rfl
    rw [eq]
  · intro g good
    have few : 384*(t g).length < f.w := erasure_bound f.sample f.hits g good
    have sub : (t g).Sublist (List.finRange (4*f.w)) := List.filter_sublist
    change ((read g).seq (fixPacket (p g))).gates.length ≤ 96*f.w
    rw [seq_size,fix_size,show (read g).gates.length = 0 from rfl,Nat.zero_add]
    exact (plan_correct.{0} f.c (fun i => decide (i ∈ t g))
      (by rw [count_sublist sub]; exact few)).1

end ThinMatmul.Straight.Add
