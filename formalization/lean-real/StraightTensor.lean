import StraightBasic
namespace ThinMatmul.Straight
open Copies (combine major minor sum_blocks join_split)
open FiniteFormula (grid)
open ScanCircuit (sumOn)
open PacketRecovery (packet_swap)
open scoped Classical
variable {A I J O R : Type} {a b c d e f n m t : Nat}

theorem Add.total (P : Add I O) (s : Schedule I) (nd : s.entries.Nodup)
    (l : List J) (x : I → J → Int) (o : O) :
    P.eval (fun i => sumOn l (x i)) o = sumOn l (fun j => P.eval (fun i => x i j) o) := by
  rw [P.matrix s nd]
  simp only [← ScanCircuit.sumOn_mul]
  rw [packet_swap]
  exact Panel.total_congr _ (fun _ _ => (P.matrix s nd _ _).symm)

theorem Can.interleave {F : Input I → Input J} {G : Input O → Input R}
    (f : Can n F) (g : Can m G) (inputs : Schedule O) (mid : Schedule J)
    (p : I → O → A) :
    Can (inputs.size*n + mid.size*m)
      (fun v : Input A => fun w : J × R =>
        G (fun o => F (fun i => v (p i o)) w.1) w.2) := by
  intro B r x z h
  have batch := f.par inputs
  refine (batch B r (fun b (j : O × I) => x b (p j.2 j.1)) z (fun _ => h _)).seq ?_
  intro s rs v
  exact (g.par mid) B s (fun b (j : J × O) => F (fun i => x b (p i j.2)) j.1)
    (rs z) (fun j => v (j.2,j.1))

namespace Bilinear

theorem tensor {P : MM a b c} {Q : MM d e f} (ok : P.Correct) (right : Q.Correct)
    (hd : 0 < d) (hf : 0 < f) :
    ∃ R : MM (a*d) (b*e) (c*f), R.Correct ∧
      R.products = P.products*Q.products ∧
      R.work ≤ d*e*P.x.gates.length + e*f*P.y.gates.length + d*f*P.z.gates.length +
        P.products*Q.work := by
  let s := P.wires.pair Q.wires
  let cast {a b d e : Nat} (i : Grid a b) (j : Grid d e) : Grid (a*d) (b*e) :=
    (combine i.1 j.1,combine i.2 j.2)
  have L := P.x.can.interleave Q.x.can (grid d e) P.wires cast
  have M := P.y.can.interleave Q.y.can (grid e f) P.wires cast
  let out := fun o : Grid (a*d) (c*f) =>
    ((minor hd o.1,minor hf o.2),(major hd o.1,major hf o.2))
  have N := (Q.z.can.interleave P.z.can P.wires (grid d f) (fun q p => (p,q))).route id out
  have valid : ∀ (X : Input (Grid (a*d) (b*e))) (Y : Input (Grid (b*e) (c*f)))
      (o : Grid (a*d) (c*f)),
      P.z.eval (fun p => Q.calcZ
        (fun j => P.x.eval (fun i => X (cast i j)) p)
        (fun j => P.y.eval (fun i => Y (cast i j)) p)
        (minor hd o.1,minor hf o.2)) (major hd o.1,major hf o.2) =
      prodAt X Y o := by
    intro X Y o
    unfold Correct at right
    simp only [right]
    change P.z.eval (fun p => sumOn (List.finRange e) (fun j =>
      P.x.eval (fun i => X (cast i (minor hd o.1,j))) p *
      P.y.eval (fun i => Y (cast i (j,minor hf o.2))) p)) _ = _
    rw [P.z.total P.wires P.nd]
    refine Eq.trans ?_ (sum_blocks (fun k => X (o.1,k) * Y (k,o.2)))
    rw [packet_swap]
    apply Panel.total_congr
    intro k _
    have v := ok (fun i => X (cast i (minor hd o.1,k)))
      (fun i => Y (cast i (k,minor hf o.2))) (major hd o.1,major hf o.2)
    simpa only [calcZ,cast,join_split,sumOn] using v
  obtain ⟨R,good,pr,w⟩ := package s (Dense.distinct_pair _ _ P.nd Q.nd)
    _ _ _ L M N valid
  refine ⟨R,good,pr.trans (Schedule.size_pair ..),Nat.le_trans w ?_⟩
  simp only [s,Schedule.size_pair,grid,Schedule.size_fin,products,work,Nat.left_distrib]
  exact Nat.le_of_eq (by ac_rfl)

theorem power {P : MM a b c} (ok : P.Correct)
    (ha : 0 < a) (hc : 0 < c)
    (hx : a*b ≤ n) (hy : b*c ≤ n) (hz : a*c ≤ n) (hw : P.work ≤ n) (t : Nat) :
    ∃ Q : MM (a^t) (b^t) (c^t), Q.Correct ∧
      Q.products = P.products^t ∧ Q.work ≤ (t+2)*n^t := by
  induction t with
  | zero =>
    simp only [Nat.pow_zero]
    obtain ⟨Q,h,r,w⟩ := direct 1 1 1
    exact ⟨Q,h,r,w⟩
  | succ t ih =>
    obtain ⟨Q,h,r,w⟩ := ih
    rw [Nat.pow_succ,Nat.pow_succ,Nat.pow_succ,Nat.pow_succ,Nat.pow_succ]
    obtain ⟨R,e,j,k⟩ := tensor h ok ha hc
    refine ⟨R,e,j.trans (by rw [r]),Nat.le_trans k ?_⟩
    calc
      _ ≤ n*Q.x.gates.length + n*Q.y.gates.length + n*Q.z.gates.length + Q.products*n :=
        Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_right _ hx)
          (Nat.mul_le_mul_right _ hy)) (Nat.mul_le_mul_right _ hz)) (Nat.mul_le_mul_left _ hw)
      _ = Q.work*n := by simp only [work,Nat.right_distrib];ac_rfl
      _ ≤ (t+2)*n^t*n := Nat.mul_le_mul_right _ w
      _ ≤ _ := by rw [Nat.mul_assoc];exact Nat.mul_le_mul_right _ (by omega)

end Bilinear
end ThinMatmul.Straight
