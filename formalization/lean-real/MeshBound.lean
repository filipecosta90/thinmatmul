import MeshMeter

/-! Monotone invoices at the four instructions. The next instruction
reads the previous gate list once as input to its own schedule. -/
set_option autoImplicit false
set_option maxHeartbeats 1400000
set_option maxRecDepth 5200
namespace ThinMatmul.Aspect.Mesh
open Scale Straight WordRAM ShortListScale
open ScanCost (cutoff)
variable {a b c d e f i j k n C B : ℕ} {s : Size} {ad : Filtered C}
  {M : Meter C ad} {x y : ℝ}

theorem Built.direct_cost (a b c : ℕ) :
    (direct a b c).P.work = 2*(a*c*b) := by
  change (Bilinear.directCode a b c).work = _
  obtain ⟨_,pr,l,r,u⟩ := Bilinear.directCode_spec a b c
  unfold Bilinear.work
  omega

theorem Script.tile_work (p : Script C ad d e f)
    (hd : 0 < d) (hf : 0 < f) (aa : i ≤ a*d) (bb : j ≤ b*e) (cc : k ≤ c*f) :
    (p.tile hd hf aa bb cc).run.P.work = (a*c*b)*(p.run.P.work+d*f) :=
  (p.run.P.tileCode_spec p.run.valid hd hf aa bb cc).2.2

theorem Script.orient_work (p : Script C ad a b c) (h : [i,j,k].Perm [a,b,c]) :
    (p.orient h).run.P.work ≤ a*c + 2*p.run.P.work := by
  let := p.run.eq
  exact (p.run.P.orient p.run.valid h).bound

theorem Script.batch_work (p : Script C ad a b c) (ha : 0<a) (hb : 0<b) (hc : 0<c)
    (u : Itinerary s C B n d) (h : ad u) (hn : 513 ≤ n) (hd : Φ n ≤ d) :
    (p.batch ha hb hc u h hn hd).run.P.work ≤
      (u.width .y*u.width .z + u.width .z*u.width .x + u.width .y*u.width .x)*p.run.P.work +
      cutoff p.run.P.products u.num*(Engine.circuit u hn hd).work := by
  let := p.run.eq
  exact (Tray.together_spec p.run.P (Engine.circuit u hn hd) p.run.valid
    (Engine.circuit_spec u hn hd).1 (positive p.run.P p.run.valid ha hb hc)
    u.num_pos (u.width_pos .y) (u.width_pos .x)).2.2

structure Bound (M : Meter C ad) (p : Script C ad a b c) (x : ℝ) : Prop where
  nonneg : 0 ≤ x
  work : (p.run.P.work:ℝ) ≤ 2^x
  count : (p.candidates:ℝ) ≤ 2^x
  bill : (p.visits M:ℝ) ≤ limit M.degree x

namespace Bound
variable {p : Script C ad a b c}

theorem mono (g : Bound M p x) (e : x ≤ y) : Bound M p y :=
  ⟨g.nonneg.trans e,g.work.trans (exp_mono e),g.count.trans (exp_mono e),
    g.bill.trans (limit_mono e)⟩

theorem direct (ha : 0<a) (hb : 0<b) (hc : 0<c) (pos : 0 ≤ x)
    (cost : (2:ℝ)*(a*c*b) ≤ 2^x) : Bound M (.direct a b c) x := by
  have le : ((Built.direct a b c).P.work:ℝ) ≤ 2^x := by
    rw [Built.direct_cost];push_cast;exact cost
  refine ⟨pos,le,?_,(Built.direct a b c).record_le ha hb hc pos le
    (by simp;positivity : ((0:ℕ):ℝ) ≤ 2^x)⟩
  change ((1:ℕ):ℝ) ≤ 2^x
  exact_mod_cast Real.one_le_rpow (by norm_num : (1:ℝ) ≤ 2) pos

theorem tile {p : Script C ad d e f} (g : Bound M p x)
    (hd : 0 < d) (hf : 0 < f) (aa : i ≤ a*d) (bb : j ≤ b*e) (cc : k ≤ c*f)
    (hi : 0 < i) (hj : 0 < j) (hk : 0 < k) (le : x ≤ y)
    (cost : ((p.tile hd hf aa bb cc).run.P.work:ℝ) ≤ 2^y) :
    Bound M (p.tile hd hf aa bb cc) (y+1) := by
  have grow := exp_mono (show y ≤ y+1 by linarith)
  refine ⟨by linarith [g.nonneg],cost.trans grow,(g.count.trans (exp_mono le)).trans grow,?_⟩
  rw [Script.visits,Nat.cast_add]
  exact (add_le_add (g.bill.trans (limit_mono le))
    ((p.tile hd hf aa bb cc).run.record_le hi hj hk (g.nonneg.trans le)
      cost (g.work.trans (exp_mono le)))).trans (limit_add y)

theorem orient (g : Bound M p x) (h : [i,j,k].Perm [a,b,c])
    (hi : 0 < i) (hj : 0 < j) (hk : 0 < k) (le : x ≤ y)
    (cost : ((p.orient h).run.P.work:ℝ) ≤ 2^y) :
    Bound M (p.orient h) (y+1) := by
  have grow := exp_mono (show y ≤ y+1 by linarith)
  refine ⟨by linarith [g.nonneg],cost.trans grow,(g.count.trans (exp_mono le)).trans grow,?_⟩
  rw [Script.visits,Nat.cast_add]
  exact (add_le_add (g.bill.trans (limit_mono le))
    ((p.orient h).run.record_le hi hj hk (g.nonneg.trans le)
      cost (g.work.trans (exp_mono le)))).trans (limit_add y)

theorem batch (g : Bound M p x)
    (ha : 0<a) (hb : 0<b) (hc : 0<c)
    (u : Itinerary s C B n d) (h : ad u) (hn : 513 ≤ n) (hd : Φ n ≤ d)
    (le : x + 83*d ≤ y) (eng : (fuel C n d:ℝ) ≤ 2^y)
    (cost : ((p.batch ha hb hc u h hn hd).run.P.work:ℝ) ≤ 2^y) :
    Bound M (p.batch ha hb hc u h hn hd) (y+2) := by
  have lift : x ≤ y := by linarith [Nat.cast_nonneg (α:=ℝ) d]
  have cnt : ((p.batch ha hb hc u h hn hd).candidates:ℝ) ≤ 2^y := by
    rw [Script.candidates,Nat.cast_mul,Nat.cast_pow,Nat.cast_ofNat,←Real.rpow_natCast]
    push_cast
    exact (exp_mul (by positivity) g.count le_rfl).trans (exp_mono le)
  have grow := exp_mono (show y ≤ y+2 by linarith)
  refine ⟨by linarith [g.nonneg],cost.trans grow,cnt.trans grow,?_⟩
  rw [Script.visits,Nat.cast_add,Nat.cast_add]
  have py := g.nonneg.trans lift
  have old : (↑(max p.run.P.work (fuel C n d)):ℝ) ≤ 2^y := by
    push_cast
    exact max_le (g.work.trans (exp_mono lift)) eng
  rw [show y+2=y+1+1 by ring]
  refine (add_le_add ?_ ?_).trans (limit_add (y+1))
  · exact (add_le_add (g.bill.trans (limit_mono lift))
      ((Nat.cast_le.mpr (M.bound u h hn hd)).trans (limit_nat py eng))).trans (limit_add y)
  exact ((p.batch ha hb hc u h hn hd).run.record_le
    (Nat.mul_pos ha (u.width_pos .y)) (Nat.mul_pos hb (u.width_pos .z))
    (Nat.mul_pos hc (u.width_pos .x)) py cost old).trans (limit_mono (by linarith))

end Bound
end ThinMatmul.Aspect.Mesh
