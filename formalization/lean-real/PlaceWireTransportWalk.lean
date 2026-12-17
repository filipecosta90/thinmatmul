import PlaceWireTransport

/-! Charge every genuine step of the packed X chain. We use the two
boundary restrictions to derive dimensions and spectator multiplicity
for the *actual* quotient, split and final-dot allocation. -/
set_option autoImplicit false
set_option maxHeartbeats 1600000
set_option maxRecDepth 6000
namespace ThinMatmul.ChainRows.Prefix.HistoryCost.WireCost.Transport
open IntegralAlgebra
open PackedBranch (Job Group Shapes batches config Dots)
open PackedFourier (Ticket loan Chain trace roll pay)
open GroupSize (xs Positive)
open MultiState (Split)
open SingleRun (issued Three)
open BudgetTransfer (Packed)
open SmoothOrders (Reserved lengthAt needed maxBits)
variable {n d μ p m t L W a k : ℕ} {plain : Bool} {T : Three n d μ}
  {bs : List (List Job)} {π : Split (2*d) a k} {E : Shapes k} {F G : Shapes a}

def walk {s : ℕ} : {ts : List Ticket} → {F G : Shapes s} →
    Chain s n ts F G → Header → Invoice Header
  | _,_,_,.done,v => ⟨v,0⟩
  | _,_,_,@Chain.step _ _ a _ bs _ _ _ _ _ E _ tail,v =>
    let p := next n ⟨a,bs⟩ E v
    let q := walk tail p.value.2
    ⟨q.value,p.bits+q.bits⟩

theorem walk_eq {s : ℕ} {ts : List Ticket} {F G : Shapes s}
    (c : Chain s n ts F G) (I : ℕ) (V : Dots) :
    (walk c (input I V)).value = input (SingleRun.run n I (trace ts)) (roll n V ts) := by
  induction c generalizing I V with
  | done => rfl
  | step π E g tail ih => simp only [walk,next_eq,ih,trace,List.map_cons,SingleRun.run,roll]

def cap (W C : ℕ) := allowance W + 3*C + ceiling W C

open Cascade.Compile (Poly)
theorem cap_poly {w c : ℕ → ℕ} (hw : Poly w) (hc : Poly c) :
    Poly (fun i => cap (w i) (c i)) := by
  have a := Poly.constant
  have s := prepare_poly ((a 2).mul (hw.power 5)) hw
  have u := ((((hw.add hw).add hw).add hw).add hw).add (a 8)
  exact ((s.add ((a 96).mul (u.power 2))).add ((a 3).mul hc)).add (ceiling_poly hw hc)

noncomputable section
variable (b : Packed L T plain) {w : needed n T.lists → ℕ}
  (R : Reserved n (2^maxBits n) (lengthAt n T.lists) p m w)
  (reader : Group.Reader (K R.1))

include R reader in
theorem walk_le {u v : List Ticket} {H : Shapes (2*d)}
    (pre : Chain (2*d) n u b.roots H)
    (post : Chain (2*d) n v H b.path.G)
    (eq : u ++ v = b.tickets)
    (hn : n ≤ W) (slots : (Initial.matrixRows L n d).size ≤ W)
    {C : ℕ} (hread : factors n + Pool.perLeg n ≤ C) :
    (walk post (input (SingleRun.run n (SingleRun.Spare.start L n d) (trace u))
      (roll n (RunLoans.initial L d) u))).bits ≤ v.length * cap W C := by
  generalize hx : b.path.G = Z at post
  induction post generalizing u with
  | done => simp [walk]
  | @step a k bs F G ts Z π E g tail ih =>
    subst Z
    let j : Ticket := ⟨a,bs⟩
    let u' := u ++ [j]
    have e' : u' ++ ts = b.tickets := by simpa [u',j] using eq
    let pre' : Chain (2*d) n u' b.roots (π.join G E) :=
      pre.append (.step π E g .done)
    obtain ⟨_,h,x,_⟩ := b.chain_boundary R reader eq pre (.step π E g tail)
    obtain ⟨_,h',x',_⟩ := b.chain_boundary R reader e' pre' tail
    have before := left_size h (x.trans slots)
    have postSize := left_size h' (x'.trans slots)
    have rest := ih pre' e' rfl
    have cross : BudgetTransfer.Packed.afterPrefix L n u' (π.join G E) =
        config (issued n (SingleRun.run n (SingleRun.Spare.start L n d) (trace u))
          (batches bs)) (pay n (roll n (RunLoans.initial L d) u) j) (π.join G E) := by
      simp only [BudgetTransfer.Packed.afterPrefix,u',trace,List.map_append,List.map_cons,
        List.map_nil,GroupSize.run_append,PackedFourier.roll_append,SingleRun.run,roll,j]
    have after := (congrArg (fun D => 0 < (xs D).length ∧ (xs D).length ≤ W) cross).mp postSize
    simp only [u',trace,List.map_append,List.map_cons,
      List.map_nil,GroupSize.run_append,PackedFourier.roll_append,SingleRun.run,roll] at rest
    have seen : j ∈ b.tickets := by rw [← eq];exact List.mem_append_right _ List.mem_cons_self
    have hl := b.belongs (batches bs) (List.mem_map_of_mem
      (f:=fun z : Ticket => batches z.blocks) seen)
    have tax := extra_le (π:=π) hn b.path.built.hu before after
    have f := lane_le (π:=π) hn ((Nat.le_add_right ..).trans hread) before after
      (length_bound b hl) (b.batch_sum hl)
    have fee := (Pool.ticketCharge_le b seen).trans
      (Nat.mul_le_mul_left _ ((Nat.le_add_left ..).trans hread))
    rw [walk,next_eq,List.length_cons,Nat.succ_mul ts.length,Nat.add_comm (_ * cap W C)]
    exact Nat.add_le_add (tax.trans (Nat.add_le_add (Nat.add_le_add_left fee _) f)) rest

end
end ThinMatmul.ChainRows.Prefix.HistoryCost.WireCost.Transport
