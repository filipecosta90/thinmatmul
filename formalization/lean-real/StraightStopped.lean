import StraightPowered
import StraightLayersCode
import StraightSourceCode
import PlainInput
import RationalStop

/-! Rational stopping and a concrete batch constructor. Real estimates occur
only in erased proofs. -/
set_option autoImplicit false
set_option maxHeartbeats 1400000
set_option maxRecDepth 4000
namespace ThinMatmul.BudgetTransfer
open ShortListScale RealScores WindowPower WeightedScan StoppedList
open GroupedCopies GroupedRect.Combine Layer IntegralList ScanCircuit Transpose
open BoundedBank (Allowed)
universe u
variable {K : Type u} [Lean.Grind.CommRing K]
  {I x y k n q d t P r C D : ℕ}

local instance : DecidableEq (Target I x y k).X :=
  inferInstanceAs (DecidableEq (GroupedRect.Combine.Block I x y))

def ratio (n d : ℕ) : ℚ := (d:ℚ)/(n:ℚ)^2

theorem ratio_eq (n d : ℕ) : (ratio n d : ℝ) = Stage.rate n d := by
  simp [ratio,Stage.rate]

structure StoppedCode (K : Type u) [Lean.Grind.CommRing K] (n q d t I x y k C : ℕ) where
  J : Type
  S : Type
  [dj : DecidableEq J]
  [ds : DecidableEq S]
  r : ℕ
  P : ℕ
  D : ℕ
  R : ℚ
  layout : Unpadded.Layout J S
  fs : List (Step K S P)
  bands : List (Band S ℚ)
  ports : StoppedList.Ports J S K I x y k r t
  covers : Covered fs (bands.map RationalStop.real)
  last : ∀ b ∈ bands, b.hi ≤ fs.length
  pad : layout.slots.size ≤ layout.orig.size*D
  fits : layout.orig.size^t ≤ I*(x*y)
  growth : (D:ℝ) ≤ Real.exp ((C:ℝ)*Φ n)
  positive : 1 ≤ D
  upper : ratio n d ≤ R
  cap : Bounded bands n (ratio n d) R
  moment : Moments (bands.map RationalStop.real) layout.slots ((d:ℝ)/(n:ℝ)^2) n exponential
  fan : P ≤ n^C
  depth : fs.length ≤ n^C
  poly : fs.length*P ≤ n^C
  tests : visits (bands.map RationalStop.real) ≤ n^C
  scores : (R:ℝ) ≤ factor C (Φ n)*((d:ℝ)/(n:ℝ)^2)
  weight : budget (bands.map RationalStop.real)*Population.ell n ≤ C*n
  size : (r:ℝ) ≤ area I x y * factor C q
  right : Network K (Input I y k) (Fin r)
  decode : Network K (Fin r) (Input I x k)
  right_ok : ∀ Y w, right.eval Y w =
      sumOn (blocks I y k).entries (fun j => ports.right w j * Y j)
  decode_ok : ∀ Z o, decode.eval Z o =
      sumOn (List.finRange r) (fun w => ports.output w o * Z w)
  vector : (right.cost:ℝ)+decode.cost ≤ area I x y * factor C q

attribute [instance] StoppedCode.dj StoppedCode.ds

@[instance_reducible] def decideTuple {S : Type} [DecidableEq S] : (n : ℕ) → DecidableEq (Tuple S n)
  | 0 => inferInstanceAs (DecidableEq Unit)
  | n+1 => by
    letI := decideTuple (S:=S) n
    exact inferInstanceAs (DecidableEq (S × Tuple S n))

attribute [local instance] decideTuple

namespace StoppedCode
variable (s : StoppedCode K n q d t I x y k C)

def table := data s.layout s.fs s.bands s.ports n (ratio n d)

def formula := s.table.formula s.fs.length

/-- The dense forms before expansion are the tensor power of the
actual program. This is the identity to establish in the construction. -/
def coefficient (i : Input I x y) (j : Input I y k) (o : Input I x k) :=
  sumOn (List.finRange s.r) fun w =>
    power (Layer.run s.fs) t (s.table.initial i) (s.ports.slot w) *
      s.ports.right w j * s.ports.output w o

theorem expanded (i : Input I x y) (j : Input I y k) (o : Input I x k) :
    s.formula.coeff i j o = s.coefficient i j o := by
  refine (StoppedList.Data.coefficient s.table s.fs.length i j o).trans ?_
  simp only [StoppedList.Data.native,table,data,checked,WindowPower.eval _ s.layout.slots,coefficient]

theorem rate_pos (p : WideList.Parameters n (Φ n) q t d) : 0 < ratio n d := by
  have np := p.positive.1
  have dp := p.positive.2.2
  unfold ratio
  positivity

theorem table_cast :
    data s.layout s.fs (s.bands.map RationalStop.real) s.ports n (Stage.rate n d) = s.table := by
  rw [← ratio_eq]
  exact RationalStop.data_eq _ _ _ _ _ _

structure Built (left vec : K → Prop) where
  terms : ((s.table.wires s.fs.length).length:ℝ) ≤ area I x y * factor (allowance C) q
  extra : (s.table.cache.length:ℝ) ≤ area I x y * factor (allowance C) (Φ n) * savingFactor n q
  networks : ∀ u v : ℕ, q ≤ u*v → { G : Batch s.formula u v //
    Allowed left G.first.gates ∧ Allowed vec G.right.gates ∧ Allowed vec G.decode.gates ∧
    (G.first.cost:ℝ) ≤ (u:ℝ)*v*area I x y*factor (allowance C) (Φ n) ∧
    (G.right.cost:ℝ)+G.decode.cost ≤ area I x y*factor (allowance C) q }

/-- Generate the actual packet decoder and all three networks, preserving
the exact wire and cache bounds of the real stopping argument. -/
def compile (hn : 513 ≤ n) (hc : 2*(C+1) ≤ n)
    (p : WideList.Parameters n (Φ n) q t d)
    (left vec : K → Prop)
    (edges : ∀ f ∈ s.fs, ∀ i, ∀ e ∈ (f i).main :: (f i).extra, left e.2)
    (vr : Allowed vec s.right.gates) (vd : Allowed vec s.decode.gates)
    (bits : ∀ j, vec (s.table.scalar s.fs.length j)) :
    s.Built left vec := by
  have hq := (phi_bounds hn).1.trans_le p.many
  have np := p.positive.1
  have dp := p.positive.2.2
  have pos := rate_pos p
  have rpos : 0 < Stage.rate n d := by unfold Stage.rate; positivity
  have gap : Stage.rate n d*(n:ℝ)*(n:ℝ) = d := by unfold Stage.rate; field_simp
  have last : ∀ b ∈ s.bands.map RationalStop.real, b.hi ≤ s.fs.length := by
    intro b hb
    obtain ⟨a,ha,rfl⟩ := List.mem_map.mp hb
    exact s.last a ha
  have count : (s.table.wires s.fs.length).length ≤ s.r * 2^(PathCount.factor C C*q) := by
    rw [← table_cast]
    apply StoppedList.Data.count
    intro z
    exact (PathCount.short p s.fs (s.bands.map RationalStop.real) s.layout.slots (Stage.rate n d)
      rpos gap s.covers last s.poly s.weight z).1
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
  have upper : (ratio n d:ℝ) ≤ (s.R:ℝ) := by exact_mod_cast s.upper
  have h := Unpadded.cache_cost s.layout s.fs (s.bands.map RationalStop.real) hn hc p
    (by exact_mod_cast pos) upper (by rw [ratio_eq]; exact le_refl _)
    s.positive s.pad s.growth ((RationalStop.bounded_iff _ _ _ _).mp s.cap)
    (by rw [ratio_eq]; exact s.moment) (Unpadded.polynomial hn s.fan)
    (Unpadded.polynomial hn s.depth) (Unpadded.polynomial hn s.tests)
    (by rw [ratio_eq]; exact s.scores) s.fits (RationalStop.asReal c)
  have raise := raise_cost (allow C).1 (Φ n)
  refine ⟨?_,?_,?_⟩
  · simpa only [formula,Nat.cast_mul,area] using terms
  · have rows := (h q (le_refl _)).1
    rw [← cacheSlots_length,RationalStop.slots] at rows
    simp only [Nat.cast_mul] at rows
    exact rows.trans (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left raise (by positivity)) saving_pos)
  · intro a b room
    have hb : 0 < b := Nat.pos_of_mul_pos_left (hq.trans_le room)
    obtain ⟨N,ok,clean,bill⟩ := Addressed.first (u:=a) s.layout s.fs s.bands s.ports n c
      (pos.trans_le s.upper) s.cap s.last hb left edges dec
    refine ⟨⟨N,V,W,ok,rv,rw⟩,clean,av,aw,?_,?_⟩
    · rw [RationalStop.cost] at bill
      have total := (Nat.cast_le (α:=ℝ)).mpr bill |>.trans (h _ room).2.1
      simp only [Nat.cast_mul] at total
      exact total.trans (mul_le_mul_of_nonneg_left raise (by positivity))
    · simpa only [Nat.cast_add,Nat.cast_mul,area] using vector

end StoppedCode
end ThinMatmul.BudgetTransfer
