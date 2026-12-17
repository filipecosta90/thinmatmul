import IntegralInitial
import IntegralHeight
import PlainInput

/-! Coordinate heights of the cleared first-input Fourier bundles.
The localization is injective, so the numerator selected by the
sparse compiler coincides with the explicitly bounded lift. -/
namespace ThinMatmul.IntegralAlgebra.Initial
open SpareCopies Layer IntegralLayers
open SmoothOrders (orders)
open PackedFourier.X (take take_raw)
noncomputable section
attribute [local instance] Lean.Grind.Semiring.natCast
variable {m n h w t d P k : ℕ} {hm : 0 < m} {S T : Type}

/-- Every raw entry is a signed unit or an entry of a single matrix
power. This additional invariant locates the coefficient before
clearing denominators. -/
def Atomic (hm : 0 < m) (h : ℕ) (x : K hm) : Prop :=
  x = 1 ∨ ∃ (p : Part m) (j : ℕ), j ≤ h ∧ ∃ i k : Fin p.size,
    x = ((matrix hm p).power j).f (Layer.delta k) i ∨
    x = ((matrix hm p).power j).g (Layer.delta k) i

def Light (hm : 0 < m) (h : ℕ) (x : K hm) :=
  ∃ c : Coeff (extension hm).h (m:E m) h, c.raw = x ∧
    Height (orders m) c.cleared (m^(3*h)) ∧ (Atomic hm h x ∨ Atomic hm h (-x))

theorem Light.fixed {x : K hm} (a : Light hm h x) :
    Height (orders m) (take (extension hm).h (m:E m) h x).cleared (m^(3*h)) := by
  obtain ⟨c,rfl,hc,_⟩ := a
  have eq : (take (extension hm).h (m:E m) h c.raw).cleared = c.cleared := by
    apply (extension hm).inj
    rw [Coeff.eq,c.eq,take_raw ⟨_,c.eq⟩]
  rw [eq]
  exact hc

theorem Light.unit (hm : 0 < m) (h : ℕ) : Light hm h 1 := by
  refine ⟨Coeff.idle _ _ _,rfl,?_,Or.inl (Or.inl rfl)⟩
  change Height _ ((m:E m)^h) _
  rw [← Lean.Grind.Semiring.natCast_pow]
  have e : Height (orders m) (1:E m) 1 := (IntegralAlgebra.one _).height
  have z := e.natural (m^h)
  change Height (orders m) (((m^h:ℕ):E m)*(1:E m)) (1*m^h) at z
  rw [Lean.Grind.Semiring.mul_one,one_mul] at z
  exact z.weaken (Nat.pow_le_pow_right hm (by omega))

theorem Light.neg {x : K hm} (a : Light hm h x) : Light hm h (-x) := by
  obtain ⟨c,rfl,hc,tag⟩ := a
  have eq : (extension hm).h.map (-c.cleared) =
      (extension hm).h.map (m:E m)^h * (-c.raw) := by
    have e := (extension hm).h.add (-c.cleared) c.cleared
    rw [Lean.Grind.Ring.neg_add_cancel,(extension hm).h.zero,c.eq] at e
    grind
  refine ⟨⟨_,_,eq⟩,rfl,?_,?_⟩
  case refine_2 =>
    rw [show - -c.raw = c.raw by grind]
    exact tag.symm
  intro i
  change ((tower m).D.coord i (-c.cleared)).natAbs ≤ _
  rw [coord_neg,Int.natAbs_neg]
  exact hc i

def LightRow (hm : 0 < m) (h : ℕ) (r : Row (K hm) S P) :=
  Light hm h r.main.2 ∧ ∀ e ∈ r.extra, Light hm h e.2

theorem LightRow.map {r : Row (K hm) S P} (a : LightRow hm h r) (f : S → T) :
    LightRow hm h (r.map f) := by
  refine ⟨a.1,?_⟩
  intro e he
  obtain ⟨u,hu,rfl⟩ := List.mem_map.mp he
  exact a.2 u hu

def Controlled (hm : 0 < m) (h : ℕ) (a : SpareCopies.Factor (K hm)) :=
  ∀ [DecidableEq a.idx], ∀ j ≤ h, ∀ x y : a.idx,
    Light hm h ((a.A.power j).f (Layer.delta y) x) ∧
    Light hm h ((a.A.power j).g (Layer.delta y) x)

theorem controlled (hm : 0 < m) (h : ℕ) (p : Part m) :
    Controlled hm h (digit hm p).factor := by
  change ∀ [DecidableEq (Fin p.size)], ∀ j ≤ h, ∀ x y : Fin p.size,
    Light hm h (((matrix hm p).power j).f (Layer.delta y) x) ∧
    Light hm h (((matrix hm p).power j).g (Layer.delta y) x)
  intro inst j le x y
  have e : inst = instDecidableEqFin p.size := Subsingleton.elim _ _
  subst inst
  constructor
  · exact ⟨(lift hm p).entry false le x y,
      Lift.entry_raw _ _ _ _ _,cleared_height hm p false le x y,
      Or.inl (Or.inr ⟨p,j,le,x,y,Or.inl rfl⟩)⟩
  · exact ⟨(lift hm p).entry true le x y,
      Lift.entry_raw _ _ _ _ _,cleared_height hm p true le x y,
      Or.inl (Or.inr ⟨p,j,le,x,y,Or.inr rfl⟩)⟩


variable (a : SpareCopies.Factor (K hm)) (ok : Controlled hm h a)

include ok in
theorem up [DecidableEq a.idx] (fit : a.rows.size ≤ P) (p : ℕ) (s : Slots h a.idx) :
    LightRow hm h ((Layer.up a.A a.rows fit h p 1).step s) := by
  simp only [Layer.up]
  split
  · rename_i hs
    refine ⟨Light.unit ..,?_⟩
    intro e he
    obtain ⟨i,_,rfl⟩ := List.mem_map.mp he
    have le : s.1.val+1 ≤ h := hs.1
    simp only [Lean.Grind.Semiring.one_mul]
    exact (ok _ le s.2 i).1
  · exact ⟨Light.unit ..,fun _ h => False.elim (List.not_mem_nil h)⟩

include ok in
theorem down [DecidableEq a.idx] (fit : a.rows.size ≤ P) (p : ℕ) (s : Slots h a.idx) :
    LightRow hm h ((Layer.down a.A a.rows fit h p 1).step s) := by
  simp only [Layer.down]
  split
  · refine ⟨Light.unit ..,?_⟩
    intro e he
    obtain ⟨i,_,rfl⟩ := List.mem_map.mp he
    have le : s.1.val ≤ h := Nat.le_of_lt_succ s.1.isLt
    simp only [Lean.Grind.Ring.neg_mul,Lean.Grind.Semiring.one_mul]
    exact (ok _ le s.2 i).2.neg
  · exact ⟨Light.unit ..,fun _ h => False.elim (List.not_mem_nil h)⟩

variable (bias : Bias ℝ) (h p : ℕ) (l : List (SpareCopies.Factor (K hm))) (s : Support l P)
    (all : ∀ a ∈ l, Controlled hm h a)

include all in
theorem shear (dir : Bool) :
    ∀ g ∈ (Layer.shear bias h p 1 dir l s).steps, ∀ i, LightRow hm h (g i) := by
  induction l with
  | nil => exact fun _ h => (List.not_mem_nil h).elim
  | cons a l ih =>
    let _ := s.eq a List.mem_cons_self
    let fit := s.size a List.mem_cons_self
    have tail := ih s.tail (fun b hb => all b (List.mem_cons_of_mem _ hb))
    have head : Controlled hm h a := all a List.mem_cons_self
    intro g hg z
    simp only [Layer.shear,Full.product] at hg
    rcases List.mem_append.mp hg with hg|hg
    · obtain ⟨q,hq,rfl⟩ := List.mem_map.mp hg
      exact (tail _ hq z.2).map _
    · obtain rfl := List.mem_singleton.mp hg
      apply LightRow.map
      cases dir
      · exact down a head fit p z.1
      · exact up a head fit p z.1

theorem swap (x : cells (h+1) l) :
    ∃ j r, Wire.swaps h p l x = some (j,r) ∧ Light hm h r := by
  induction l with
  | nil => exact ⟨(),1,rfl,Light.unit ..⟩
  | cons a l ih =>
    change Slots h a.idx × cells (h+1) l at x
    obtain ⟨j,r,e,hr⟩ := ih x.2
    refine ⟨((partner p x.1.1,x.1.2),j),(if SpareCopies.left p x.1.1 then -1 else 1)*r,?_,?_⟩
    · change Wire.product (Wire.swapWire p) (Wire.swaps h p l) x = _
      simp only [Wire.product,Wire.swapWire,e]
      rfl
    · split
      · rw [Lean.Grind.Ring.neg_mul,Lean.Grind.Semiring.one_mul]; exact hr.neg
      · rw [Lean.Grind.Semiring.one_mul]; exact hr

theorem signed :
    ∀ g ∈ (Wire.block (P:=P) bias (Wire.swaps h p l)).steps, ∀ i, LightRow hm h (g i) := by
  intro g hg z
  obtain rfl := List.mem_singleton.mp hg
  refine ⟨?_,fun _ he => (List.not_mem_nil he).elim⟩
  change Light hm h ((Wire.swaps h p l z).getD (z,(0:K hm))).2
  obtain ⟨i,u,hu,e⟩ := swap h p l z
  rw [hu]
  exact e


include all in
theorem program :
    ∀ g ∈ Program.steps (blocks bias h 1 l s), ∀ i, LightRow hm h (g i) := by
  intro g hg z
  obtain ⟨b,hb,hm⟩ := List.mem_flatMap.mp hg
  have mat (p : ℕ) (hb : b ∈ matchingBlocks bias h 1 l s p) : LightRow _ h (g z) := by
    simp only [matchingBlocks,List.mem_cons,List.not_mem_nil,or_false] at hb
    rcases hb with rfl|rfl|rfl|rfl
    · exact signed bias h p l g hm z
    · exact shear bias h p l s all true g hm z
    · exact shear bias h p l s all false g hm z
    · exact shear bias h p l s all true g hm z
  exact (List.mem_append.mp hb).elim (mat 0) (mat 1)

theorem compiled (fs : List (Step (K hm) S P))
    (ok : ∀ g ∈ fs, ∀ i, LightRow hm h (g i)) (small : m ≤ 2^k) :
    ∀ f ∈ cleared (PackedFourier.X.compile (extension hm).h (m:E m) h fs),
      EdgeBits m (k*(3*h)) f := by
  intro f hf i e he
  obtain ⟨g,hg,rfl⟩ := List.mem_map.mp hf
  obtain ⟨u,hu,rfl⟩ := List.mem_map.mp hg
  have pay {x : K hm} (hx : Light hm h x) :
      Height (orders m) (take (extension hm).h (m:E m) h x).cleared (2^(k*(3*h))) := by
    rw [pow_mul]
    exact hx.fixed.weaken (Nat.pow_le_pow_left small _)
  rcases List.mem_cons.mp he with rfl|he
  · exact pay (ok u hu i).1
  · obtain ⟨v,hv,rfl⟩ := List.mem_map.mp he
    obtain ⟨b,hb,rfl⟩ := List.mem_map.mp hv
    exact pay ((ok u hu i).2 b hb)

theorem normal_eq (hm : 0 < m) (w t : ℕ) :
    (PackedFourier.X.power (inverse hm (w:=w)) t).cleared = (((m/w:ℕ):E m)^t) := by
  induction t with
  | zero =>
    exact (Lean.Grind.Semiring.pow_zero (m:E m)).trans (Lean.Grind.Semiring.pow_zero _).symm
  | succ t ih =>
    rw [Lean.Grind.Semiring.pow_succ,← ih]
    rfl

theorem normal (hm : 0 < m) (w t : ℕ) (small : m ≤ 2^k) :
    EdgeBits m (k*t) (PackedFourier.X.factor (P:=P) h l (inverse hm (w:=w)) t).cleared := by
  intro i e he
  rcases List.mem_cons.mp he with rfl|he
  · change Height (orders m) (PackedFourier.X.power (inverse hm (w:=w)) t).cleared _
    rw [normal_eq,← Lean.Grind.Semiring.natCast_pow,pow_mul]
    have e : Height (orders m) (1:E m) 1 := (IntegralAlgebra.one _).height
    have z := e.natural ((m/w)^t)
    change Height (orders m) ((((m/w)^t:ℕ):E m)*(1:E m)) (1*(m/w)^t) at z
    rw [Lean.Grind.Semiring.mul_one,one_mul] at z
    exact z.weaken (Nat.pow_le_pow_left ((Nat.div_le_self m w).trans small) t)
  · exact (List.not_mem_nil he).elim

theorem enlarge {b c : ℕ} {f : Step (E m) S P} (hb : EdgeBits m b f)
    (le : b ≤ c) : EdgeBits m c f := by
  intro i e he
  exact (hb i e he).weaken (Nat.pow_le_pow_right (by decide) le)

variable {H p : ℕ} {gs : SingleRun.Lists} {W : SmoothOrders.needed n gs → ℕ}
  (R : SmoothOrders.Reserved n H (SmoothOrders.lengthAt n gs) p m W)

theorem controls (t : ℕ) : ∀ a ∈ rows R t, Controlled R.1 (radius n) a := by
  intro a ha
  obtain ⟨u,hu,rfl⟩ := List.mem_map.mp (PackedFourier.X.bundle_mem (roots R) ha)
  obtain ⟨v,rfl⟩ := ((digits_spec R.1 (pos_order R) (fit_order R).2.2).2.2.2 u hu).2
  exact controlled _ _ v

theorem edges (small : m ≤ 2^k) (t : ℕ) :
    ∀ f ∈ cleared (execute R t), EdgeBits m (k * max (3*radius n) t) f := by
  intro f hf
  rw [execute,PackedFourier.X.normalize,IntegralLayers.cleared,List.map_append] at hf
  rcases List.mem_append.mp hf with hf|hf
  · exact enlarge (compiled (radius n) _ (program _ _ _ _ (controls R t)) small f hf)
      (Nat.mul_le_mul_left _ (le_max_left _ _))
  · obtain rfl := List.mem_singleton.mp hf
    exact enlarge (normal _ _ _ _ _ small) (Nat.mul_le_mul_left _ (le_max_right _ _))



open SmoothOrders (commonBits maxBits)
open Population (ell r)

theorem radius_bound (hn : 513 ≤ n) : n^12 ≤ radius n ∧ radius n ≤ n^24 := by
  have up : 2^(ell n) ≤ n^2 := by
    have e : 2^((n-1).log2) ≤ n-1 := Nat.log2_self_le (by omega)
    rw [ell,pow_succ,pow_two]
    exact Nat.mul_le_mul (e.trans (Nat.sub_le _ _)) (by omega)
  rw [radius,mul_comm 12,pow_mul]
  refine ⟨Nat.pow_le_pow_left (Population.ell_lower _) _,?_⟩
  exact (Nat.pow_le_pow_left up 12).trans_eq (pow_mul n 2 12).symm

theorem common_bits (hn : 513 ≤ n) : commonBits n ≤ n^4 := by
  have e : 2456 ≤ n^2 := by nlinarith
  have a : (ell n)^2 ≤ n := by have := BlockVariance.logarithm hn; omega
  exact (Nat.mul_le_mul (Nat.mul_le_mul_right n e) a).trans_eq (by ring)

theorem width_bound (hn : 513 ≤ n) : width n ≤ n^31 := by
  have large : 2 ≤ n^26 := (show 2 ≤ n by omega).trans (Nat.le_self_pow (by decide) n)
  have e : n^26+2 ≤ n^26*n :=
    (show n^26+2 ≤ n^26*2 by omega).trans (Nat.mul_le_mul_left _ (by omega))
  exact (Nat.mul_le_mul_left (n^4) e).trans_eq (by ring)

theorem edge_bound (hn : 513 ≤ n) (hu : d ≤ n^5)
    (fit : t*(n+1) ≤ d*ell n^2) :
    commonBits n * max (3*radius n) t ≤ n^29 := by
  have a : (ell n)^2 ≤ n := by have := BlockVariance.logarithm hn; omega
  have b : t ≤ n^6 := (Nat.le_mul_of_pos_right _ (Nat.succ_pos _)).trans
    (fit.trans ((Nat.mul_le_mul hu a).trans_eq (pow_succ n 5).symm))
  have c : max (3*radius n) t ≤ n^25 :=
    max_le ((Nat.mul_le_mul (show 3 ≤ n by omega) (radius_bound hn).2).trans_eq (by ring))
      (b.trans (Nat.pow_le_pow_right (by omega) (by decide)))
  exact (Nat.mul_le_mul (common_bits hn) c).trans_eq (by ring)

theorem dimensions (hn : 513 ≤ n) (hd : n*r n*ell n ≤ d) (hu : d ≤ n^5) :
    width n ≤ n^31 ∧
    ((pieces n d).map (fun a => (execute R a.length).length)).sum ≤ n^7 ∧
    ((pieces n d).map (fun a => exponent (execute R a.length))).sum ≤ n^31 := by
  obtain ⟨dep,ex⟩ := costs R hn hd
  refine ⟨width_bound hn,dep.trans ?_,ex.trans ?_⟩
  · exact (Nat.mul_le_mul (Nat.mul_le_mul_right n (show 54 ≤ n by omega)) hu).trans_eq (by ring)
  · exact (Nat.mul_le_mul
      (Nat.mul_le_mul (Nat.mul_le_mul_right n (show 56 ≤ n by omega)) hu)
      (radius_bound hn).2).trans_eq (by ring)

/-- All three stage types, in every bundle of the actual three-run
reservation. No extra bound on the modulus is required. -/
theorem actual {M : ℕ} (a : SingleRun.Three n d M) (hn : 513 ≤ n) (hm : M^2 ≤ n)
    (hd : n*r n*ell n ≤ d) (hu : d ≤ n^5)
    {W : SmoothOrders.needed n a.lists → ℕ}
    (spec : SmoothOrders.Reserved n (2^maxBits n) (SmoothOrders.lengthAt n a.lists) p m W) :
    ∀ b ∈ pieces n d, ∀ f ∈ cleared (execute spec b.length), EdgeBits m (n^29) f := by
  have num := SmoothOrders.distinct_lengths (gs := a.lists) hn (SingleRun.convolution n)
    fun _ hs => (SingleRun.transform_cap a hn hm hd hu hs).2
  have small := spec.2.2.1.trans (SmoothOrders.common_bound num)
  intro b hb f hf
  exact enlarge (edges spec small b.length f hf) (edge_bound hn hu (short hn hd b hb))



open BudgetTransfer (bitCap)
open ShortListScale (Φ)

/-- The first leg's initial programs meet the simultaneous numerical
limits used for the fan, depth, grade budget, and edge and scale bits. -/
theorem limits {M C : ℕ} (a : SingleRun.Three n d M) (hn : 513 ≤ n) (hm : M^2 ≤ n)
    (hd : n*r n*ell n ≤ d) (hu : d ≤ n^5) (hc : 90 ≤ C)
    {W : SmoothOrders.needed n a.lists → ℕ}
    (spec : SmoothOrders.Reserved n (2^maxBits n) (SmoothOrders.lengthAt n a.lists) p m W) :
    width n ≤ n^C ∧
    ((pieces n d).map (fun a => (execute spec a.length).length)).sum ≤ n^C ∧
    ((pieces n d).map (fun a => WindowPower.budget (gradesFor spec a.length))).sum * ell n ≤ C*n ∧
    ((pieces n d).map (fun a => exponent (execute spec a.length))).sum ≤ bitCap n C ∧
    ∀ b ∈ pieces n d, ∀ f ∈ cleared (execute spec b.length), EdgeBits m (bitCap n C) f := by
  obtain ⟨fan,steps,ex⟩ := dimensions spec hn hd hu
  have cap : n^31 ≤ bitCap n C := by
    have base : n ≤ 2^(Φ n) := (Nat.le_mul_of_pos_right n
      (show 0 < BlockVariance.sigma n by have := (BlockVariance.parameters hn).1; omega)).trans
        Nat.lt_two_pow_self.le
    refine (Nat.pow_le_pow_left base 31).trans ?_
    rw [bitCap,← pow_mul,mul_comm (Φ n)]
    exact Nat.pow_le_pow_right (by decide) (Nat.mul_le_mul_right _ (by omega))
  refine ⟨fan.trans (Nat.pow_le_pow_right (by omega) (by omega)),
    steps.trans (Nat.pow_le_pow_right (by omega) (by omega)),
    (budget_total spec hn hd).trans (Nat.mul_le_mul_right _ hc),ex.trans cap,?_⟩
  intro b hb f hf
  exact enlarge (actual a hn hm hd hu spec b hb f hf)
    ((Nat.pow_le_pow_right (by omega : 0 < n) (by decide : 29 ≤ 31)).trans cap)

end
end ThinMatmul.IntegralAlgebra.Initial
