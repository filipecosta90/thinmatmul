import StraightOrient

namespace ThinMatmul.Straight
open Copies (major minor sum_blocks join_split)
open FiniteFormula (grid)
open ScanCircuit (sumOn)
open PacketRecovery (packet_swap)
variable {A I J O R : Type} {a b c d e f : Nat}

namespace Add

variable [DecidableEq O] [DecidableEq J] (P : Add I J) (Q : Add O R)
  (s : Schedule O) (t : Schedule J) (p : I → O → A)

def interleave : Add A (J × R) :=
  ((P.par s).route (fun x => p x.2 x.1) Prod.swap).seq (Q.par t)

@[simp] theorem interleave_size :
    (P.interleave Q s t p).gates.length =
      s.size*P.gates.length + t.size*Q.gates.length := by simp [interleave]

theorem interleave_eval (x : Input A) (w : J × R) :
    (P.interleave Q s t p).eval x w =
      Q.eval (fun o => P.eval (fun i => x (p i o)) w.1) w.2 := by
  simp only [interleave,seq_eval,par_eval,route_eval]
  rfl

end Add
namespace Bilinear

def pairIndex (i : Grid a b) (j : Grid d e) : Grid (a*d) (b*e) :=
  (Copies.combine i.1 j.1,Copies.combine i.2 j.2)

def tensorCode (P : MM a b c) [DecidableEq P.W] (Q : MM d e f)
    (hd : 0 < d) (hf : 0 < f) : MM (a*d) (b*e) (c*f) :=
  package (P.wires.pair Q.wires) (Dense.distinct_pair _ _ P.nd Q.nd)
    (P.x.interleave Q.x (grid d e) P.wires pairIndex)
    (P.y.interleave Q.y (grid e f) P.wires pairIndex)
    ((Q.z.interleave P.z P.wires (grid d f) (fun q p => (p,q))).route id
      (fun o => ((minor hd o.1,minor hf o.2),(major hd o.1,major hf o.2))))

theorem tensorCode_spec (P : MM a b c) [DecidableEq P.W] (Q : MM d e f)
    (ok : P.Correct) (right : Q.Correct) (hd : 0 < d) (hf : 0 < f) :
    let T := P.tensorCode Q hd hf
    T.Correct ∧ T.products = P.products*Q.products ∧
      T.work = d*e*P.x.gates.length + e*f*P.y.gates.length + d*f*P.z.gates.length +
        P.products*Q.work := by
  refine ⟨?_,Schedule.size_pair ..,?_⟩
  · intro X Y o
    simp only [tensorCode,package_eval,Add.route_eval,Add.interleave_eval]
    change P.z.eval (fun p => Q.calcZ
      (fun j => P.x.eval (fun i => X (pairIndex i j)) p)
      (fun j => P.y.eval (fun i => Y (pairIndex i j)) p)
      (minor hd o.1,minor hf o.2)) (major hd o.1,major hf o.2) = _
    unfold Correct at right
    simp only [right]
    change P.z.eval (fun p => sumOn (List.finRange e) (fun j =>
      P.x.eval (fun i => X (pairIndex i (minor hd o.1,j))) p *
      P.y.eval (fun i => Y (pairIndex i (j,minor hf o.2))) p)) _ = _
    rw [P.z.total P.wires P.nd]
    refine Eq.trans ?_ (sum_blocks (fun k => X (o.1,k) * Y (k,o.2)))
    rw [packet_swap]
    apply Panel.total_congr
    intro k _
    have v := ok (fun i => X (pairIndex i (minor hd o.1,k)))
      (fun i => Y (pairIndex i (k,minor hf o.2))) (major hd o.1,major hf o.2)
    simpa only [calcZ,pairIndex,join_split,sumOn] using v
  · simp only [work,products,tensorCode,package,Add.interleave_size,Add.route_size,
      Schedule.size_pair,grid,Schedule.size_fin,Nat.left_distrib]
    ac_rfl

end Bilinear
end ThinMatmul.Straight
