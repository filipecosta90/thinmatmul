import RouteJob

/-! The incoming and returned products separate into one batch multiplier
and an auxiliary reserve. The auxiliary reserve is independent of the
rank, even with different shared-index lengths on the active roots. -/
namespace ThinMatmul.PackedBranch.Parallel.Method
open Lean.Grind
open PackedHistory (Batch Rank)
open PackedRestriction (Node)
open ReaderSwap (p mult rounded chunk)
universe u
variable {K : Type u} [CommRing K] {j : Job} {s n : Nat} {second : Bool}

private theorem prod_scale {t : Nat} (f g : Fin t → Nat) :
    (List.ofFn (fun i => f i*g i)).prod = (List.ofFn f).prod*(List.ofFn g).prod := by
  induction t with
  | zero => simp
  | succ t ih =>
    rw [List.ofFn_succ,List.ofFn_succ,List.ofFn_succ,List.prod_cons,List.prod_cons,List.prod_cons,
      ih (fun i => f i.succ) (fun i => g i.succ)]
    ac_rfl

private theorem prod_const (k t : Nat) :
    (List.ofFn (fun _ : Fin t => k)).prod = k^t := by
  induction t with
  | zero => simp
  | succ t ih => rw [List.ofFn_succ,List.prod_cons,ih,Nat.pow_succ']

private theorem prod_labels (second : Bool) (n : Nat) (l : List (Fin 4)) :
    (l.map (fun i => mult second (decide (i=3)) n)).prod =
      (p second n+1)^(l.length-l.count 3) := by
  induction l with
  | nil => simp
  | cons a l ih =>
    have le := List.count_le_length (a:=3) (l:=l)
    rw [List.map_cons,List.prod_cons,ih,List.length_cons,List.count_cons]
    by_cases h : a = 3
    · simp [h,mult]
    · simp [h,mult,show l.length + 1 - l.count 3 = l.length-l.count 3+1 by omega,Nat.pow_succ']

variable (z : Method K j)

def extra (w : Fin j.batch.s → Nat) :=
  (List.ofFn (fun i => (z.n+1)*w i)).prod

def back (w : Fin j.batch.s → Nat) :=
  z.extra (fun i => rounded z.second z.n (w i))

theorem cost_eq (w : Fin j.batch.s → Nat) : z.cost w = z.extra w * j.entry := by
  have e (i : Fin j.batch.s) :
      capacity z.second z.n (w i) = (z.n+1)*w i*(j.p+1) := by
    rw [capacity,z.count]; ac_rfl
  unfold cost
  simp only [e]
  rw [prod_scale (fun i => (z.n+1)*w i) (fun _ => j.p+1),prod_const]
  rfl

theorem give_eq (a : Layout s j) (w : Fin j.batch.s → Nat) (h : Rank j.batch) :
    z.give a w h = z.back w * j.exit := by
  unfold give cash
  rw [prod_scale (fun i => (z.n+1)*rounded z.second z.n (w i))
    (fun i => mult z.second (Split.bits a.active h i) z.n)]
  apply congrArg (z.back w * ·)
  have q := prod_labels z.second z.n (List.ofFn (a.active.labels h))
  rw [List.length_ofFn,exchange_count,z.count,List.map_ofFn] at q
  exact q

theorem back_eq (w : Fin j.batch.s → Nat)
    (exactly : ∀ i, ReaderSwap.chunk z.second z.n ∣ w i) : z.back w = z.extra w := by
  unfold back
  refine congrArg z.extra (funext fun i => ?_)
  exact Nat.mul_div_cancel' (exactly i)

private theorem place_place (b : Batch) (V : Dots) (d e : Nat) :
    place b (place b V d) e = place b V e := by
  funext i
  by_cases h : i = b.held <;> simp [place,h]

noncomputable def funded (a : Layout s j) (I : Nat) (V : Dots)
    (w : Fin j.batch.s → Nat) (exactly : ∀ i, ReaderSwap.chunk z.second z.n ∣ w i)
    (paid : z.extra w ∣ V j.batch.held) :
    Node ((config I (times V j.before) a.start).tensor K)
      (fun h => (config I (times V j.after) (a.next h)).tensor K) := by
  let Q := V j.batch.held / z.extra w
  have q : Q*z.extra w = V j.batch.held := Nat.div_mul_cancel paid
  have room : Q*z.cost w ≤ times V j.before j.batch.held := by
    rw [cost_eq,← Nat.mul_assoc,q,j.times_before]
    exact Nat.le_of_eq (by simp [place])
  have f := z.node a I (times V j.before) Q w room
  have shapes (h : Rank j.batch) :
      place j.batch (times V j.before) (Q*z.give a w h) = times V j.after := by
    rw [give_eq,z.back_eq w exactly,← Nat.mul_assoc,q,j.times_before,j.times_after,place_place]
  simp only [shapes] at f
  exact f

end ThinMatmul.PackedBranch.Parallel.Method
