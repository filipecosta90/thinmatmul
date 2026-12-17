import PlainPacketComputed
import AddressFirst
import ThinMatmul.BoundedFirst
import ThinMatmul.PlainPacket
import ThinMatmul.AllowedPaths
import CacheCost
import ThinMatmul.StoppedCache
import ThinMatmul.PathCount

/-!
# Build the simultaneous list from the original linear maps

The inputs below contain the one-factor graded program and the two
unexpanded vector maps. The stored forms, their indices, the expanded
products and all three resulting networks are constructed here.
-/
namespace ThinMatmul.BudgetTransfer
open ShortListScale RealScores WindowPower WeightedScan StoppedList
open GroupedCopies GroupedRect.Combine Layer IntegralList ScanCircuit Transpose
noncomputable section
universe u
variable {K : Type u} [Lean.Grind.CommRing K]
  {I x y k n q d t P r C D : ℕ} {S J : Type} [DecidableEq S] [DecidableEq J]
  {γ R : ℝ}

local instance : DecidableEq (Target I x y k).X :=
  inferInstanceAs (DecidableEq (GroupedRect.Combine.Block I x y))

def allowance (C : ℕ) : ℝ := (6*C+32:ℝ) + (C:ℝ) + PathCount.factor C C + 2

theorem allow (C : ℕ) :
    6*(C:ℝ)+32 ≤ allowance C ∧ (C:ℝ)+PathCount.factor C C+2 ≤ allowance C := by
  unfold allowance
  constructor <;> linarith [show 0 ≤ (PathCount.factor C C:ℝ) by positivity,
    show 0 ≤ (C:ℝ) by positivity]

theorem accounts {m w v b : ℕ} (hq : 0 < q)
    (count : (r:ℝ) ≤ m*factor C q) (wires : w ≤ r * 2^(PathCount.factor C C*q))
    (raw : (v:ℝ) ≤ m*factor C q) (bill : b ≤ v+3*w) :
    (w:ℝ) ≤ m*factor (allowance C) q ∧ (b:ℝ) ≤ m*factor (allowance C) q := by
  let L : ℝ := (C:ℝ)+PathCount.factor C C
  have h : (w:ℝ) ≤ r*factor (PathCount.factor C C) q := by
    unfold factor
    rw [← Nat.cast_mul,Real.rpow_natCast]
    exact_mod_cast wires
  have hi : (w:ℝ) ≤ m * factor L q := by
    rw [show L = _ from rfl,add,← mul_assoc]
    exact h.trans (mul_le_mul_of_nonneg_right count nonneg)
  have lo : (v:ℝ) ≤ m * factor L q :=
    raw.trans (mul_le_mul_of_nonneg_left (raise_cost
      (le_add_of_nonneg_right (Nat.cast_nonneg _)) q) (Nat.cast_nonneg m))
  have extra : (4:ℝ) ≤ factor 2 q := by
    have a := absorb 2 hq
    norm_num at a
    exact a
  have lim : 4*(m * factor L q) ≤ (m:ℝ) * factor (allowance C) q := by
    rw [mul_comm,mul_assoc]
    apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg _)
    refine (mul_le_mul_of_nonneg_left extra nonneg).trans ?_
    rw [← add]
    exact raise_cost (allow C).2 _
  have hb : (b:ℝ) ≤ v+3*(w:ℝ) := by exact_mod_cast bill
  constructor <;> linarith [show 0 ≤ (w:ℝ) by positivity]

/-- One-stage data, before the stopping rule. The cost limits refer
to wires and programs that have no dependence on the stopped list. -/
structure Stage (K : Type u) [Lean.Grind.CommRing K] (n q d t I x y k C : ℕ) where
  J : Type
  S : Type
  [dj : DecidableEq J]
  [ds : DecidableEq S]
  r : ℕ
  P : ℕ
  D : ℕ
  R : ℝ
  layout : Unpadded.Layout J S
  fs : List (Step K S P)
  bands : List (Band S ℝ)
  ports : StoppedList.Ports J S K I x y k r t
  covers : Covered fs bands
  last : ∀ b ∈ bands, b.hi ≤ fs.length
  pad : layout.slots.size ≤ layout.orig.size*D
  fits : layout.orig.size^t ≤ I*(x*y)
  growth : (D:ℝ) ≤ Real.exp ((C:ℝ)*Φ n)
  positive : 1 ≤ D
  upper : (d:ℝ)/(n:ℝ)^2 ≤ R
  cap : Bounded bands n ((d:ℝ)/(n:ℝ)^2) R
  moment : Moments bands layout.slots ((d:ℝ)/(n:ℝ)^2) n exponential
  fan : P ≤ n^C
  depth : fs.length ≤ n^C
  poly : fs.length*P ≤ n^C
  tests : visits bands ≤ n^C
  scores : R ≤ factor C (Φ n)*((d:ℝ)/(n:ℝ)^2)
  weight : budget bands*Population.ell n ≤ C*n
  size : (r:ℝ) ≤ area I x y * factor C q
  right : Network K (Input I y k) (Fin r)
  decode : Network K (Fin r) (Input I x k)
  right_ok : ∀ Y w, right.eval Y w =
      sumOn (blocks I y k).entries (fun j => ports.right w j * Y j)
  decode_ok : ∀ Z o, decode.eval Z o =
      sumOn (List.finRange r) (fun w => ports.output w o * Z w)
  vector : (right.cost:ℝ)+decode.cost ≤ area I x y * factor C q

attribute [instance] Stage.dj Stage.ds

open BoundedBank (Allowed)

structure RestrictedCosts (n q : ℕ) (A : ℝ) {r e : ℕ}
    (F : ListForm K (Target I x y k) r e) (left vec : K → Prop) : Prop where
  terms : (r:ℝ) ≤ area I x y * factor A q
  extra : (e:ℝ) ≤ area I x y * factor A (Φ n) * savingFactor n q
  networks : ∀ a b : ℕ, q ≤ a*b → ∃ G : Batch F a b,
    Allowed left G.first.gates ∧ Allowed vec G.right.gates ∧ Allowed vec G.decode.gates ∧
    (G.first.cost:ℝ) ≤ (a:ℝ)*b*area I x y*factor A (Φ n) ∧
    (G.right.cost:ℝ)+G.decode.cost ≤ area I x y*factor A q

namespace Stage
variable (s : Stage K n q d t I x y k C)

def rate (n d : ℕ) := (d:ℝ)/(n:ℝ)^2
def table := data s.layout s.fs s.bands s.ports n (rate n d)

def formula := by
  classical
  exact s.table.formula s.fs.length

/-- The dense forms before expansion are the tensor power of the
actual program. This is the identity to establish in the construction. -/
def coefficient (i : Input I x y) (j : Input I y k) (o : Input I x k) :=
  sumOn (List.finRange s.r) fun w =>
    power (Layer.run s.fs) t (s.table.initial i) (s.ports.slot w) *
      s.ports.right w j * s.ports.output w o

theorem expanded (i : Input I x y) (j : Input I y k) (o : Input I x k) :
    s.formula.coeff i j o = s.coefficient i j o := by
  classical
  refine (StoppedList.Data.coefficient s.table s.fs.length i j o).trans ?_
  simp only [StoppedList.Data.native,table,data,checked,WindowPower.eval _ s.layout.slots,coefficient]


theorem restricted (hn : 513 ≤ n) (hc : 2*(C+1) ≤ n)
    (p : WideList.Parameters n (Φ n) q t d)
    (left vec : K → Prop)
    (edges : ∀ f ∈ s.fs, ∀ i, ∀ e ∈ (f i).main :: (f i).extra, left e.2)
    (vr : Allowed vec s.right.gates) (vd : Allowed vec s.decode.gates)
    (bits : ∀ j, vec (s.table.scalar s.fs.length j)) :
    RestrictedCosts n q (allowance C) s.formula left vec := by
  classical
  have hq := (phi_bounds hn).1.trans_le p.many
  have np := p.positive.1
  have dp := p.positive.2.2
  have pos : 0 < rate n d := by unfold rate; positivity
  have gap : rate n d*(n:ℝ)*(n:ℝ) = d := by unfold rate; field_simp
  have count := s.table.count (n := s.fs.length) (fun z =>
    (PathCount.short p s.fs s.bands s.layout.slots (rate n d)
      pos gap s.covers s.last s.poly s.weight z).1)
  let pick := s.table.origin s.fs.length
  let coeff := s.table.scalar s.fs.length
  let V := PathBatch.right s.right pick coeff
  let W := PathBatch.decode s.decode pick
  obtain ⟨rv,rw⟩ := PathBatch.equations s.ports.right s.ports.output
    s.right s.decode s.right_ok s.decode_ok pick coeff
  obtain ⟨av,aw⟩ := PathBatch.allowed s.right s.decode pick coeff vr vd bits
  have vw : V.cost = s.right.cost + 2*(s.table.wires s.fs.length).length :=
    (PathBatch.cost s.right s.decode pick coeff).1
  have ww : W.cost + s.r = s.decode.cost + (s.table.wires s.fs.length).length :=
    (PathBatch.cost s.right s.decode pick coeff).2
  obtain ⟨terms,vector⟩ := accounts (C:=C) (m:=I*(x*y))
    (v:=s.right.cost+s.decode.cost) (b:=V.cost+W.cost) hq
    (by simpa only [area,Nat.cast_mul] using s.size) count
    (by simpa only [area,Nat.cast_mul,Nat.cast_add] using s.vector) (by omega)
  obtain ⟨c,dec⟩ := PlainPacket.Computed.construct (K:=K) left pos s.upper p.positive.2.1
  have h := Unpadded.cache_cost s.layout s.fs s.bands hn hc p pos s.upper
    (le_refl _) s.positive s.pad s.growth s.cap s.moment (Unpadded.polynomial hn s.fan)
    (Unpadded.polynomial hn s.depth) (Unpadded.polynomial hn s.tests) s.scores s.fits c
  have raise := raise_cost (allow C).1 (Φ n)
  refine ⟨?_,?_,?_⟩
  · simpa only [formula,Nat.cast_mul,area] using terms
  · have rows := (h q (le_refl _)).1
    rw [← cacheSlots_length] at rows
    simp only [Nat.cast_mul] at rows
    exact rows.trans (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left raise (by positivity)) saving_pos)
  · intro a b room
    have hb : 0 < b := Nat.pos_of_mul_pos_left (hq.trans_le room)
    obtain ⟨N,ok,clean,bill⟩ := Addressed.first (u:=a) s.layout s.fs s.bands s.ports n c
      (pos.trans_le s.upper) s.cap s.last hb left edges dec
    refine ⟨⟨N,V,W,ok,rv,rw⟩,clean,av,aw,?_,?_⟩
    · have total := (Nat.cast_le (α:=ℝ)).mpr bill |>.trans (h _ room).2.1
      simp only [Nat.cast_mul] at total
      exact total.trans (mul_le_mul_of_nonneg_left raise (by positivity))
    · simpa only [Nat.cast_add,Nat.cast_mul,area] using vector

theorem costs (hn : 513 ≤ n) (hc : 2*(C+1) ≤ n)
    (p : WideList.Parameters n (Φ n) q t d) :
    Costs n q (allowance C) s.formula := by
  have h := s.restricted hn hc p (fun _ => True) (fun _ => True)
    (by intros; trivial) (by intro c i h; trivial) (by intro c i h; trivial) (by intros; trivial)
  refine ⟨h.terms,h.extra,fun a b room => ?_⟩
  obtain ⟨N,_,_,_,bounds⟩ := h.networks a b room
  exact ⟨N,bounds⟩

end Stage
end
end ThinMatmul.BudgetTransfer
