import RamProbeArray

/-! Expand the concrete tiled panel down to the digit scans, their
transpose, elementary load maps and scatter. The sums over short
words, the tile summation and recovery expression trees are explicit. -/
namespace ThinMatmul.WordRAM.Flat
open Straight Panel
open Straight.Add
open DisjointRecovery Universal
namespace Probe

variable {I J : Type}

def formula (f : J → Straight.Add I Unit) (h : ∀ j, Probe (f j) ((f j).gates.length+1)) :
    (g : Form J) → Probe (formCode f g) ((formCode f g).gates.length+1)
  | .zero => by rw [formCode];exact leaf _
  | .read j => h j
  | .add a b => by
    rw [formCode]
    exact (diff false (formula f h a) (formula f h b)).relax (by rw [Straight.Add.diff_size];omega)
  | .sub a b => by
    rw [formCode]
    exact (diff true (formula f h a) (formula f h b)).relax (by rw [Straight.Add.diff_size];omega)

variable {n Q s : ℕ} (B : Batch Q s n) (g : B.Ready)

def delta (j : Fin Q) (i : Fin s) (t : BLabel B) :
    Probe (deltaCode B j i t) ((deltaCode B j i t).gates.length+1) :=
  diff true (leaf _) (leaf _)

def recoveryView : Probe (Straight.Add.outputs B) ((Straight.Add.outputs B).gates.length+1+n+s+Q+1) := by
  unfold Straight.Add.outputs
  dsimp only
  rw [select_size]
  let f := fun j i k => formCode (deltaCode B j i) (formAt B j k)
  let h := fun j i k => formula (deltaCode B j i) (delta B j i) (formAt B j k)
  let fi := fun j i => Straight.Add.collect (f j i) (List.finRange n)
  let fj := fun j => Straight.Add.collect (fi j) (List.finRange s)
  have e1 (j i) : Probe (fi j i) ((fi j i).gates.length+1+n) := by
    simpa only [List.length_finRange] using gather (f j i) 1 (h j i) (List.finRange n)
  have e2 (j) : Probe (fj j) ((fj j).gates.length+1+n+s) := by
    simp only [add_assoc]
    apply Probe.relax (gather (fi j) (1+n)
      (fun i => (e1 j i).relax (by omega)) (List.finRange s))
    unfold fj
    rw [List.length_finRange]
    omega
  exact ((gather fj (1+n+s) (fun j => (e2 j).relax (by omega))
    (List.finRange Q)).select _).relax (by unfold fj fi f;rw [List.length_finRange];omega)

variable {D A : Type} [DecidableEq D] [DecidableEq A] {d : ℕ}
    (α : Schedule D) (nd : α.entries.Nodup) (hd : 0 < d) (l : List A)

def face (z : D) : Probe (faceOn α nd hd l z) 4 :=
  (((((leaf _).pair (leaf _)).select _).route _ _).trim _)

def dual : Probe (dualOn α nd hd l) 4 :=
  (((leaf _).route _ _).route _ _).trim _

def left : Probe (leftCode B g) 10 :=
  (((face _ _ _ _ _).route _ _).tap (face _ _ _ _ _)).select _

def feedView : Probe (feedCode B) (2+(extra B.alpha B.d).length+(Straight.store B).length+1) := by
  unfold feedCode
  exact (uniform _ _ (fun k => uniform _ _ (fun i =>
    (leaf _).seq (summing (short B))) (extra B.alpha B.d)) (Straight.store B)).select _

def right : Probe (rightCode B g)
    (1+(2+(extra B.alpha B.d).length+(Straight.store B).length+1+4)+1) :=
  ((leaf _).tap ((feedView B).seq (dual _ _ _ _))).select _

def entry : Probe (gatherCode B g) 6 :=
  (leaf _).seq (((face _ _ _ _ _).route _ _).pair ((leaf _).repeatOn (Straight.store B)))

def answer : Probe (answerCode B g) (6+((Straight.Add.outputs B).gates.length+1+n+s+Q+1)) :=
  (entry B g).seq (recoveryView B)

end Probe
end ThinMatmul.WordRAM.Flat
