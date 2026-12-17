import RamProbePanel

namespace ThinMatmul.WordRAM.Flat
open Straight Panel
open Straight.Add
open FiniteFormula (grid)
variable {a b Q s n : ℕ}

def ceiling (a b : ℕ) := 3000000000*a*b+32

theorem caps (B : Batch Q s n) (g : B.Ready) (ha : Q*s ≤ a) (hb : s ≤ b) :
    12 ≤ ceiling a b ∧
    1+(1+(2+(extra B.alpha B.d).length+(Straight.store B).length+1+4)+1+1) ≤
      ceiling a b ∧
    6+((Straight.Add.outputs B).gates.length+1+n+s+Q+1)+1+4 ≤ ceiling a b := by
  have big := Nat.mul_le_mul ha hb
  have store : (Straight.store B).length ≤ 2*Q := g.storage_length.2
  have o : (Straight.Add.outputs B).gates.length ≤ 2000000006*(Q*s*s) := by
    apply le_trans _ (answerCode_size B g)
    rw [answerCode,seq_size]
    exact Nat.le_add_left ..
  have e : (extra B.alpha B.d).length ≤ s*s := by
    rw [←g.full]
    exact (Nat.le_mul_of_pos_right _ (Nat.pow_pos (by decide : 0 < 8))).trans
      (extra_bound _ g.large _)
  have lower : s*s ≤ Q*s*s := by rw [mul_assoc Q];exact Nat.le_mul_of_pos_left _ B.pq
  have base : Q ≤ Q*s*s := (Nat.le_mul_of_pos_right _ B.ps).trans
    (Nat.le_mul_of_pos_right _ B.ps)
  have sm : s ≤ s*s := Nat.le_mul_of_pos_right _ B.ps
  have sn := g.dims.2.2.2.1
  rw [ceiling,mul_assoc]
  omega

def tileView (B : Batch Q s n) (g : B.Ready) (ha : Q*s ≤ a) (hb : s ≤ b) :
    View (Bilinear.panelsCode a b B g) (ceiling a b) := by
  let sched := Schedule.fin (Batch.tileList a b Q s).length
  obtain ⟨h₁,h₂,h₃⟩ := caps B g ha hb
  refine ⟨?_,?_,?_⟩
  · exact ((Probe.leaf _).seq ((Probe.left B g).par sched)).relax h₁
  · exact ((Probe.leaf _).seq ((Probe.right B g).par sched)).relax h₂
  · exact (((Probe.answer B g).par sched).seq
      ((Probe.leaf _).seq (((Probe.summing (List.range (Panel.count b s))).par
        (grid a n)).select _))).relax h₃

end ThinMatmul.WordRAM.Flat
namespace ThinMatmul.WordRAM.Flat
open Straight Panel
open FiniteFormula (grid)
variable {a b n : ℕ}
set_option exponentiation.threshold 262144

def directView (a b n : ℕ) : View (Bilinear.directCode a b n) 3 :=
  ⟨(Probe.leaf _).relax (by decide),(Probe.leaf _).relax (by decide),
    ((Probe.summing (List.finRange b)).par (grid a n)).route _ _⟩

def View.raise {P : MM a b n} {m l : ℕ} (z : View P m) (h : m ≤ l) : View P l :=
  ⟨z.x.relax h,z.y.relax h,z.z.relax h⟩

set_option maxHeartbeats 500000 in
def narrowView (ha : n^262144 ≤ a) (hb : n^262144 ≤ b) (hn : 0<n) :
    View (panelCode ha hb hn) (ceiling a b) := by
  unfold panelCode narrow
  dsimp only
  by_cases h : n < 4
  · rw [dite_eq_left h]
    exact (directView a b n).raise (by unfold ceiling;omega)
  rw [dite_eq_right h]
  have base : 2 ≤ n.log2 := Nat.le_of_not_lt (fun h' =>
    h ((Nat.log2_lt (Nat.ne_of_gt hn)).mp h'))
  let m := n.log2+1
  let t := 16*m
  let d := 512*t
  let p := 2^32
  let Q := p^t
  let s := p^(d/2)
  have fit : Q*s*n ≤ n^262144 := batch_fit (n := n) (p := p) (m := m) (d := d) (t := t)
    rfl base rfl rfl rfl rfl rfl
  have qs := (Nat.le_mul_of_pos_right (Q*s) hn).trans fit
  have sm : s ≤ Q*s := Nat.le_mul_of_pos_left _ (Nat.pow_pos (Nat.pow_pos (by decide)))
  exact tileView _ _ (qs.trans ha) (sm.trans (qs.trans hb))

def panelVisits (ha : 0<a) (hb : 0<b) :=
  let h := span_spec ha hb
  let z := narrowView h.2.1 h.2.2.1 h.1
  z.install

theorem panelVisits_spec (ha : 0<a) (hb : 0<b) :
    (panelVisits ha hb).1 = (Choice.panel ha hb).P ∧
    (panelVisits ha hb).2 ≤ ceiling a b * (200000000001*a*b) := by
  let h := span_spec ha hb
  let z := narrowView h.2.1 h.2.2.1 h.1
  obtain ⟨eq,le⟩ := View.install_ok z
  refine ⟨eq,le.trans (Nat.mul_le_mul_left _ ?_)⟩
  have w := (panelCode_spec h.2.1 h.2.2.1 h.1).2.2
  have s := Nat.mul_le_mul_left a ((Nat.le_self_pow (by decide : 262144≠0) _).trans h.2.2.1)
  exact (Nat.add_le_add (Nat.mul_le_mul_left 2 w) s).trans_eq (by ring)

end ThinMatmul.WordRAM.Flat
