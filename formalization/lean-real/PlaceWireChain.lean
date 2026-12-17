import PlaceWireBudget

/-! Charge every genuine step of the packed X chain. We use the two
boundary restrictions to derive dimensions and spectator multiplicity
for the *actual* quotient, split and final-dot allocation. -/
set_option autoImplicit false
set_option maxHeartbeats 1600000
set_option maxRecDepth 6000
namespace ThinMatmul.ChainRows.Prefix.HistoryCost.WireCost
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
noncomputable section

def stepFee (n I : ℕ) (V : Dots) (E : Shapes k) (bs : List (List Job)) (F G : Shapes a) :=
  single n I (spectators a n V E).length a (startRows n I F).length
    (innerRows n I bs G).length (endRows n I bs G).length (batches bs)

theorem step_le {I C : ℕ} {V : Dots} (hn : n ≤ W) (hd : d ≤ n^5)
    (hread : readFee n 0 ≤ C)
    (before : 0 < (xs (config I V (π.join F E))).length ∧
      (xs (config I V (π.join F E))).length ≤ W)
    (after : 0 < (xs (config (issued n I (batches bs))
      (pay n V ⟨a,bs⟩) (π.join G E))).length ∧
      (xs (config (issued n I (batches bs)) (pay n V ⟨a,bs⟩) (π.join G E))).length ≤ W)
    (hl : (batches bs).length ≤ n^6) (hm : 1 + mass (batches bs) ≤ n^100) :
    stepFee n I V E bs F G ≤ groupMax W C := by
  rw [← atEnd (n:=n) π I V bs G E] at after
  have us := Nat.pos_of_mul_pos_left after.1
  have zs := Nat.pos_of_mul_pos_right after.1
  have sz := (Nat.le_mul_of_pos_right _ us).trans after.2
  have ux := (Nat.le_mul_of_pos_left _ zs).trans after.2
  have xx := (Nat.le_mul_of_pos_right _ us).trans ((atStart π I V n F E).trans before.2)
  have sx := (roots_le π).trans (Nat.mul_le_mul_left 2 (hd.trans (Nat.pow_le_pow_left hn 5)))
  exact single_le hn ((copies_le before.1).trans before.2) ux sx xx
    ((inner_le zs).trans sz) sz hl hm hread

def journey {s : ℕ} : {ts : List Ticket} → {F G : Shapes s} →
    Chain s n ts F G → ℕ → Dots → ℕ
  | _,_,_,.done,_,_ => 0
  | _,_,_,@Chain.step _ _ a _ bs F G _ _ _ E _ tail,I,V =>
      stepFee n I V E bs F G +
      journey tail (issued n I (batches bs)) (pay n V ⟨a,bs⟩)

variable (b : Packed L T plain) {w : needed n T.lists → ℕ}
  (R : Reserved n (2^maxBits n) (lengthAt n T.lists) p m w)
  (reader : Group.Reader (K R.1))

include R reader in
theorem chain_le {u v : List Ticket} {H : Shapes (2*d)}
    (pre : Chain (2*d) n u b.roots H)
    (post : Chain (2*d) n v H b.path.G)
    (eq : u ++ v = b.tickets)
    (hn : n ≤ W) (slots : (Initial.matrixRows L n d).size ≤ W)
    {C : ℕ} (hread : readFee n 0 ≤ C) :
    journey post (SingleRun.run n (SingleRun.Spare.start L n d) (trace u))
      (roll n (RunLoans.initial L d) u) ≤ v.length * groupMax W C := by
  generalize hx : b.path.G = Z at post
  induction post generalizing u with
  | done => simp [journey]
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
    rw [journey,List.length_cons,Nat.succ_mul ts.length,Nat.add_comm (_ * groupMax W C)]
    exact Nat.add_le_add (step_le (π:=π) hn b.path.built.hu hread before after
      (length_bound b hl) (b.batch_sum hl)) rest

end
end ThinMatmul.ChainRows.Prefix.HistoryCost.WireCost
