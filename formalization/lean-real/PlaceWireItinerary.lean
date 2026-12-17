import PlaceWireTransportWalk
import PlaceWireTransportStart

/-! The data consumed by each outer source generator. Retain each
ticket together with its incoming header, its passive multiplicity
and its outgoing header. -/
set_option autoImplicit false
set_option maxHeartbeats 1300000
set_option maxRecDepth 5600
namespace ThinMatmul.ChainRows.Prefix.HistoryCost.WireCost.Transport
open PackedBranch (Job Shapes batches Dots)
open PackedFourier (Ticket Chain trace roll pay)
open SingleRun (issued)
variable {s n L d : ℕ} {F G : Shapes s} {ts : List Ticket}

structure Visit where
  ticket : Ticket
  incoming : Header
  passiveCount : ℕ
  outgoing : Header

def itinerary {s : ℕ} : {ts : List Ticket} → {F G : Shapes s} →
    Chain s n ts F G → Header → Invoice (List Visit × Header)
  | _,_,_,.done,v => ⟨([],v),2⟩
  | _,_,_,@Chain.step _ _ a _ bs _ _ _ _ _ E _ tail,v =>
    let t := Ticket.mk a bs
    let p := next n t E v
    let q := itinerary tail p.value.2
    ⟨(⟨t,v,p.value.1,p.value.2⟩::q.value.1,q.value.2),p.bits+q.bits+16⟩

noncomputable def specification {s : ℕ} : {ts : List Ticket} → {F G : Shapes s} →
    Chain s n ts F G → ℕ → Dots → List Visit
  | _,_,_,.done,_,_ => []
  | _,_,_,@Chain.step _ _ a _ bs _ _ _ _ _ E _ tail,I,V =>
    let t := Ticket.mk a bs
    let J := issued n I (batches bs)
    let Z := pay n V t
    ⟨t,input I V,(spectators a n V E).length,input J Z⟩::specification tail J Z

theorem itinerary_ok (c : Chain s n ts F G) (I : ℕ) (V : Dots) :
    (itinerary c (input I V)).value =
      (specification c I V,input (SingleRun.run n I (trace ts)) (roll n V ts)) := by
  induction c generalizing I V with
  | done => rfl
  | step π E g tail ih =>
    simp only [itinerary,next_eq,ih,specification,trace,List.map_cons,SingleRun.run,roll]

theorem itinerary_cost (c : Chain s n ts F G) (v : Header) :
    (itinerary c v).bits = (walk c v).bits + 16*ts.length + 2 := by
  induction c generalizing v with
  | done => rfl
  | step π E g tail ih =>
    simp only [itinerary,walk,List.length_cons,ih,Nat.mul_succ]
    omega

def headers (L n d : ℕ) {F' G' : Shapes (2*d)} (c : Chain (2*d) n ts F' G') :=
  let x := initial L n d
  let y := itinerary c x.value
  (⟨y.value,x.bits+y.bits⟩ : Invoice (List Visit × Header))

theorem headers_ok {F' G' : Shapes (2*d)} (c : Chain (2*d) n ts F' G') :
    (headers L n d c).value =
    (specification c (SingleRun.Spare.start L n d) (RunLoans.initial L d),
      input (SingleRun.run n (SingleRun.Spare.start L n d) (trace ts))
        (roll n (RunLoans.initial L d) ts)) := by
  simp only [headers,initial_ok,itinerary_ok]

theorem headers_cost {F' G' : Shapes (2*d)} (c : Chain (2*d) n ts F' G') :
    (headers L n d c).bits = (initial L n d).bits +
      ((walk c (input (SingleRun.Spare.start L n d) (RunLoans.initial L d))).bits +
        16*ts.length + 2) := by
  simp only [headers,initial_ok,itinerary_cost]

end ThinMatmul.ChainRows.Prefix.HistoryCost.WireCost.Transport
