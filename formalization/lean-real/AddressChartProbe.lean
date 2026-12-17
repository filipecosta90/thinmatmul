import AddressChartLayout
import GradeBoardCost

/-! A finite table stores the physical addresses of the occupied rows.
The lookup stops at the first match. Its price counts every visited
address and equality comparison. No inverse-placement oracle is used. -/
set_option autoImplicit false
set_option maxHeartbeats 1800000
set_option maxRecDepth 6300
namespace ThinMatmul.IntegralAlgebra.Initial.Replay.GradeMeter
open BlockVariance
open SpareCopies ReaderPolicy WindowPower
open ChainRows.Prefix.Machine
open ChainRows.Prefix.Machine.Space
open PackedBranch (Job Dots Shapes Plan)
open LiveCap (Site Marked)
open LiveChart (First)
open Adaptive (cfg)
open Cascade.Compile (Poly)
open LiveChart.Cost (Room layoutFee)
variable {n d s N I m r h c B τ Q : ℕ} {V : Dots} {jobs : List Job} {F G : Shapes s}
    {q : Plan s jobs F G} {u : Site n d s jobs V} {z : Adaptive}
    {X Y U S A T : Type}

variable [DecidableEq S]

def probe (p : T ↪ S) (i : S) : List T → Bill (Option T)
  | [] => ⟨none,1⟩
  | t::ts =>
    if p t = i then ⟨some t,4⟩
    else let v := probe p i ts; ⟨v.out,4+v.fee⟩

theorem probe_ok (p : T ↪ S) (i : S) (ts : List T) :
    (probe p i ts).out = ts.find? (fun t => decide (p t = i)) ∧
    (probe p i ts).fee ≤ 4*ts.length+1 := by
  induction ts with
  | nil => simp [probe]
  | cons t ts ih =>
    by_cases h : p t = i
    · simp [probe,h]
      omega
    · simp [probe,h,ih.1]
      omega

def locateRow (rows : Schedule T) (p : T ↪ S) (i : S) := probe p i rows.entries

theorem locate_ok (rows : Schedule T) (p : T ↪ S) (i : S) :
    (locateRow rows p i).out = (layout rows p).get i ∧
    (locateRow rows p i).fee ≤ 4*rows.size+1 :=
  probe_ok _ _ _

omit [DecidableEq S] in
theorem size_le (all : Schedule S) (rows : Schedule T) (p : T ↪ S)
    (nd : rows.entries.Nodup) : rows.size ≤ all.size := by
  have h : rows.entries.map p ⊆ all.entries := fun i _ => all.covers i
  simpa only [Schedule.size,List.length_map] using
    (nd.map p.injective).length_le_of_subset h

attribute [local csimp] LiveChart.layout_eq

variable (a : Room u N) (o : LiveChart.Cut.Order u F) (mark : Marked (cfg n z) u.chunk q)
    (rows : Schedule (Carrier (h+1) r (A × First I u.kept F)))
    (p : Carrier (h+1) r (A × First I u.kept F) ↪ S)

def describeRow (i : S) : Bill (Option (List ℕ × List Split)) :=
  let y := locateRow rows p i
  match y.out with
  | none => ⟨none,y.fee+1⟩
  | some t =>
    let x := LiveChart.Cost.compile a o I mark
    let l := letters h r t.1
    let k := describe u.word (x.out.symm t.2.2).1
    ⟨some (l,k), y.fee+x.fee+4*(l.length+k.length+1)⟩

theorem describeRow_eq (i : S) :
    (describeRow a o mark rows p i).out =
      placedRow rows p (LiveChart.layout o I z) i := by
  unfold describeRow placedRow
  dsimp only
  rw [(locate_ok rows p i).1]
  cases (layout rows p).get i with
  | none => rfl
  | some t => simp only [Option.map_some,(LiveChart.Cost.compile a o I mark).law]

theorem count_describe (l : List Move) (x : Tuple l) : (describe l x).length = l.length := by
  induction l with
  | nil => rfl
  | cons m l ih => exact congrArg Nat.succ (ih x.2)

def lookupFee (N B : ℕ) :=
  4*B+1+layoutFee N + 4*(4*N + LiveChart.Cost.letterBound N + 1)

theorem describeRow_le (i : S) (room : rows.size ≤ B) (len : r ≤ 4*N) :
    (describeRow a o mark rows p i).fee ≤ lookupFee N B := by
  have sc := (locate_ok rows p i).2
  have lc := LiveChart.Cost.layout_bound a o I mark
  have wc : u.word.length ≤ LiveChart.Cost.letterBound N := by
    rw [LiveChart.Cost.word_length o]
    exact LiveChart.Cost.letter_le a a.digits.1
  unfold describeRow lookupFee
  dsimp only
  cases (locateRow rows p i).out with
  | none => dsimp only; omega
  | some t =>
    simp only [letters_len,count_describe]
    omega

end ThinMatmul.IntegralAlgebra.Initial.Replay.GradeMeter
