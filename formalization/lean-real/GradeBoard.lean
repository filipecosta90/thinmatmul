import GradeWindowPrice
import PrintMachine

/-! Include both endpoint wires and the inactive rows when stamping
a branch onto the ambient register schedule. -/
set_option autoImplicit false
set_option maxHeartbeats 1000000
set_option maxRecDepth 6200
namespace ThinMatmul.IntegralAlgebra.Initial.Replay.GradeMeter
open BlockVariance
open SpareCopies ReaderPolicy WindowPower
open ChainRows.Prefix.Machine
open ChainRows.Prefix.Machine.Space
variable {n m h r τ Q : ℕ} {X J I S U Y : Type} {ms : List Move}

def board (h count : ℕ) (o : Option (List ℕ × List Split)) : Bill (List Fraction) :=
  match o with
  | none => ⟨[zero] ++ List.replicate (1+8*count) zero ++ [zero],3+8*count⟩
  | some (a,b) =>
    let y := scoreRow h a b count
    ⟨[zero] ++ y.out ++ [zero], 3 + 8*count + y.fee⟩

theorem frames_count (hn : 2 ≤ n) (l : List (RationalStop.Frame (E m) n h X)) :
    (RationalStop.timing hn l).bs.length = 8*l.length := by
  induction l with
  | nil => rfl
  | cons w l ih =>
    simp only [RationalStop.timing,RationalStop.Timing.join,List.length_append, List.length_map,
      RationalStop.Frame.timing,List.length_ofFn,ih,List.length_cons]
    omega

theorem stamp_size (hm : 0 < m) (hn : 2 ≤ n) {g : X → ℚ}
    (ws : List (WindowData (E m) n r g)) (pos : 0 < τ) :
    (stamp hm h hn ws pos).bs.length = 1 + 8*ws.length := by
  simp only [stamp,RationalStop.Timing.close,List.length_cons,frames_count,List.length_map]
  omega

def placedRow [DecidableEq S] (rows : Schedule (Carrier (h+1) r (I × X)))
    (p : Carrier (h+1) r (I × X) ↪ S) (e : (Tuple ms × J) ≃ X) (i : S) :=
  ((layout rows p).get i).map (fun z => (letters h r z.1,describe ms (e.symm z.2.2).1))

theorem board_ok [DecidableEq S] [DecidableEq I] [DecidableEq X]
    (hm : 0 < m) (hn : 2 ≤ n) (e : (Tuple ms × J) ≃ X)
    (ws : List (WindowData (E m) n r (LiveChart.points e ∘ Prod.snd : I × X → ℚ)))
    (pos : 0 < τ) (si : Schedule U) (sx : Schedule Y)
    (rows : Schedule (Carrier (h+1) r (I × X)))
    (p : Carrier (h+1) r (I × X) ↪ S) (dst : Y ↪ S)
    (entry : U ↪ Carrier h r (I × X)) (out : Y → Carrier h r (I × X))
    (wide : ChainRows.Prefix.Machine.width n ≤ Q) (i : S) :
    (board h ws.length (placedRow rows p e i)).out.map Fraction.read =
      grades (printTape si sx rows p dst entry out (stamp hm h hn ws pos) wide) i := by
  rw [printTape,seq,seq,rewire]
  unfold placedRow
  cases eq : (layout rows p).get i with
  | none =>
    rw [absent _ _ _ eq]
    simp only [board,Option.map_none,stamp_size,List.map_append,List.map_replicate,
      List.map_cons,List.map_nil,zero_value]
    rfl
  | some z =>
    rw [present _ _ _ _ eq]
    have lem := from_windows hm hn ws pos z _ (describe_eq ms (e.symm z.2.2).1)
    simp only [Option.map_some,board,List.map_append,List.map_cons,List.map_nil,zero_value,lem]
    rfl

end ThinMatmul.IntegralAlgebra.Initial.Replay.GradeMeter
