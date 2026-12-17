import PlaceWireTransportLedger

/-! Evaluate the complete X placement charge without a noncomputable
tail-dimension function. The next ticket consumes the two carried
dimensions produced by its predecessor. -/
set_option autoImplicit false
set_option maxHeartbeats 1500000
set_option maxRecDepth 6500
namespace ThinMatmul.ChainRows.Prefix.HistoryCost.WireCost.Transport
open PackedBranch (Job Shapes batches Dots)
open MultiState (Shape)
open PackedFourier (Chain Ticket loan)
open SingleRun (issued)
open Pool (runLeg runLeg_eq)
variable {k a s n : ℕ} {ts : List Ticket} {F G : Shapes s}

def tally (n : ℕ) (b : Header) (E : Shapes k) (bs : List (List Job)) (F G : Shapes a) :
    ℕ × ℕ :=
  let t := Ticket.mk a bs
  let u := (passive n t E b.x b.y).value
  let r := (runLeg n t 2).value
  let v := (runLeg n t 1).value
  let q := form n b.copies u r v (batches bs)
  let L := (Pool.power 2 (SingleRun.loan 29 n*a)).value
  let X := (prepare b.copies L L (Shape.x ∘ F)).value.length
  let Y := (prepare q.value.2.1 r v (Shape.x ∘ G)).value.length
  let Z := (prepare q.value.2.2.1 q.value.2.2.2.1 q.value.2.2.2.2 (Shape.x ∘ G)).value.length
  (single n b.copies u a X Y Z (batches bs),q.bits)

theorem tally_eq (n I : ℕ) (V : Dots) (E : Shapes k) (bs : List (List Job))
    (F G : Shapes a) :
    tally n (input I V) E bs F G = (stepFee n I V E bs F G,laneFee n I V E bs a) := by
  dsimp only [tally,input]
  rw [passive_eq n ⟨a,bs⟩ E V,runLeg_eq,runLeg_eq,Pool.power_eq,form_eq]
  dsimp only [stepFee,laneFee]
  rw [prepare_eq,prepare_eq,prepare_eq,end_length]
  rw [← SingleRun.loan_eq a n 2]
  rfl

def run : {ts : List Ticket} → {F G : Shapes s} → Chain s n ts F G → Header → ℕ × ℕ
  | _,_,_,.done,_ => (0,0)
  | _,_,_,@Chain.step _ _ a _ bs F G _ _ _ E _ tail,b =>
    let q := tally n b E bs F G
    let y := run tail (next n ⟨a,bs⟩ E b).value.2
    (q.1+y.1,q.2+y.2)

theorem run_eq (c : Chain s n ts F G) (I : ℕ) (V : Dots) :
    run c (input I V) = (journey c I V,laneJourney c I V) := by
  induction c generalizing I V with
  | done => rfl
  | step π E g tail ih =>
    simp only [run,tally_eq,next_eq,ih,journey,laneJourney]

end ThinMatmul.ChainRows.Prefix.HistoryCost.WireCost.Transport
