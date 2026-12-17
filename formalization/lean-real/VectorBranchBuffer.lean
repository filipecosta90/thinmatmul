import VectorBranchLoad

/-!
# A sparse layer using one temporary bank

On a pair of banks, use a single balanced grade bit. Sources are in
the original bank, results in the temporary bank. A wire restores
the results to their original addresses. All other entries pass
through unchanged.
-/
namespace ThinMatmul.IntegralAlgebra.VectorBranch.Buffer
open IntegralLayers (raw cleared exponent Factor Coeff)
open GradedMoments (Digit outcomes values variance Bit)
open BudgetTransfer (GradeLaw)
open WindowPower (Band budget)
open Layer (Layout Row applyStep)
open ChainRows (locate locate_at locate_some)
open Stack (Plain)
noncomputable section
open Classical
attribute [local instance] Lean.Grind.Semiring.natCast
variable {n d C P B m : ℕ} {hm : 0 < m} {X S : Type}

def half : Digit ℝ where
  bit := ⟨1/2,by norm_num,by norm_num⟩
  letters := [true,false]
  balance := by change ((2:ℕ):ℝ)*(1/2) = ((1:ℕ):ℝ); norm_num

def band (X : Type) : Band (X × Bool) ℝ :=
  ⟨0,1,1,by decide,fun i => values half (!i.2),fun _ => true⟩

theorem paired (hn : 0 < n) (hd : 0 < d) (s : Schedule X) :
    GradeLaw n d C (band X) (s.pair Schedule.bits).entries := by
  change GradeLaw _ _ _ _ (s.entries.flatMap _)
  induction s.entries with
  | nil => exact .zero _ (by simp)
  | cons i l ih =>
    rw [List.flatMap_cons]
    apply GradeLaw.append _ ih
    apply GradeLaw.array _ [half]
    · exact Nat.pow_pos hn
    · have : (1:ℝ) ≤ d := by exact_mod_cast hd
      norm_num [variance,Bit.var,half,band]
      linarith
    · exact List.Perm.of_eq (by simp [Schedule.bits,outcomes,band,half])

def placement (f : X × Bool ↪ S) : Layout (X × Bool) S :=
  ⟨f,locate f,locate_at f,locate_some f⟩

abbrev plainFactor (g : Plain hm P X) :
    Factor (extension hm).h (m:E m) X P := ⟨0,g⟩

def write (f : X × Bool ↪ S) (g : Plain hm P X) (x : X) :
    Row (Coeff (extension hm).h (m:E m) 0) S (P+1) where
  main := (f (x,true),Graded.zeroCoeff hm 0)
  extra := ((g x).main::(g x).extra).map (fun z => (f (z.1,false),z.2))
  fit := by simp only [List.length_map,List.length_cons]; exact Nat.succ_le_succ (g x).fit

def stage (f : X × Bool ↪ S) (g : Plain hm P X) :
    Factor (extension hm).h (m:E m) S (P+1) :=
  ⟨0,fun i => match locate f i with
    | some (x,true) => write f g x
    | _ => Row.single i (Coeff.idle _ _ _)⟩

theorem stored (f : X × Bool ↪ S) (g : Plain hm P X) (v : S → K hm) (x : X) :
    applyStep (stage f g).raw v (f (x,true)) =
      applyStep (plainFactor g).raw (fun z => v (f (z,false))) x := by
  simp only [applyStep,Factor.raw,IntegralLayers.coeffs,stage,locate_at,write,Row.eval,
    Row.read,Graded.zeroCoeff,Lean.Grind.Semiring.zero_mul,GradedExpansion.Plan.sumOn,
    List.map_map,plainFactor]
  rw [Lean.Grind.Semiring.add_comm,Lean.Grind.Semiring.add_zero]
  rfl

theorem idle (f : X × Bool ↪ S) (g : Plain hm P X) (v : S → K hm)
    (i : S) (miss : locate f i = none) :
    applyStep (stage f g).raw v i = v i := by
  simp only [applyStep,Factor.raw,IntegralLayers.coeffs,stage,miss,Row.single,
    Row.eval,Row.read,Coeff.idle,GradedExpansion.Plan.sumOn,List.map_nil,List.sum_nil,
    Lean.Grind.Semiring.one_mul,Lean.Grind.Semiring.add_zero]

theorem stage_bits (f : X × Bool ↪ S) (g : Plain hm P X)
    (bits : EdgeBits m B (plainFactor g).cleared) :
    EdgeBits m B (stage f g).cleared := by
  intro i z hz
  have idbits (i : S) (z : S × E m)
      (h : z ∈ [(i,((m:E m)^0))]) :
      Height (SmoothOrders.orders m) z.2 (2^B) := by
    obtain rfl := List.mem_singleton.mp h
    simp only [Lean.Grind.Semiring.pow_zero]
    exact Height.weaken (IntegralAlgebra.one _).height Nat.one_le_two_pow
  simp only [Factor.cleared,IntegralLayers.coeffs,stage] at hz
  cases h : locate f i with
  | none => rw [h] at hz; exact idbits i _ hz
  | some j =>
    obtain ⟨x,b⟩ := j
    rw [h] at hz
    cases b with
    | false => exact idbits i _ hz
    | true =>
      rcases List.mem_cons.mp hz with rfl|hz
      · exact Height.zero _ _
      obtain ⟨a,ha,rfl⟩ := List.mem_map.mp hz
      obtain ⟨b,hb,rfl⟩ := List.mem_map.mp ha
      rcases List.mem_cons.mp hb with rfl|hb
      · exact bits x _ List.mem_cons_self
      · exact bits x _ (List.mem_cons_of_mem _ (List.mem_map.mpr ⟨_,hb,rfl⟩))

variable (u : Schedule X) (s : Schedule S) (nd : u.entries.Nodup) (sd : s.entries.Nodup)
  (hn : 0 < n) (hd : 0 < d)

def grade (f : X × Bool ↪ S) := Graded.embedBand (placement f) (band X)

theorem rising (f : X × Bool ↪ S) (g : Plain hm P X) :
    (grade f).Law [(stage f g).raw] := by
  intro j q h _ i
  obtain rfl := List.mem_singleton.mp (List.mem_of_getElem? h)
  simp only [Factor.raw,IntegralLayers.coeffs,stage]
  cases e : locate f i with
  | none => simp [Row.single]
  | some z =>
    obtain ⟨x,b⟩ := z
    cases b with
    | false => simp [Row.single]
    | true =>
      obtain rfl := locate_some f _ _ e
      refine ⟨rfl,?_⟩
      intro a ha
      obtain ⟨b,hb,rfl⟩ := List.mem_map.mp ha
      obtain ⟨c,hc,rfl⟩ := List.mem_map.mp hb
      simp [grade,Graded.embedBand,placement,locate_at,band,values,half]
      ring

def first (nd : u.entries.Nodup) (sd : s.entries.Nodup) (hn : 0 < n) (hd : 0 < d) (f : X × Bool ↪ S) (g : Plain hm P X) : Graded hm n d C (P+1) s where
  fs := [stage f g]
  bs := [grade f]
  law := by
    constructor
    · intro b hb
      obtain rfl := List.mem_singleton.mp hb
      exact rising f g
    · intro j hj
      change j < 1 at hj
      exact ⟨_,List.mem_singleton_self _,⟨Nat.zero_le _,hj⟩,rfl⟩
  stop := by intro b hb; obtain rfl := List.mem_singleton.mp hb; exact le_rfl
  grade := by
    intro b hb
    obtain rfl := List.mem_singleton.mp hb
    exact Graded.embedGrade (placement f) s
      (Dense.distinct_pair _ _ nd (by simp [Schedule.bits])) sd _ (paired hn hd u)

variable {u s} (nd : u.entries.Nodup) (sd : s.entries.Nodup)

def Eff (B k : ℕ) (g : Graded hm n d C P s) :=
  g.fs.length = k ∧ budget g.bs = k ∧ exponent g.fs = 0 ∧ g.Small B

theorem Eff.append {g f : Graded hm n d C P s} {j k : ℕ} (x : Eff B j g) (y : Eff B k f) :
    Eff B (j+k) (g.append f) := by
  refine ⟨?_,(Graded.cost ..).trans (congrArg₂ (· + ·) x.2.1 y.2.1),?_,x.2.2.2.append y.2.2.2⟩
  · exact List.length_append.trans (congrArg₂ (· + ·) x.1 y.1)
  · change exponent (g.fs ++ f.fs) = 0
    rw [exponent,List.map_append,List.sum_append]
    exact (congrArg₂ (· + ·) x.2.2.1 y.2.2.1).trans rfl

theorem run_append (g f : Graded hm n d C P s) (v : S → K hm) :
    Layer.run (raw (g.append f).fs) v = Layer.run (raw f.fs) (Layer.run (raw g.fs) v) := by
  change Layer.run (raw (g.fs ++ f.fs)) v = _
  rw [show raw (g.fs ++ f.fs) = raw g.fs ++ raw f.fs from List.map_append,Layer.run_append]

def empty (hm : 0 < m) (n d C P : ℕ) (s : Schedule S) : Graded hm n d C P s where
  fs := []
  bs := []
  law := ⟨by simp,by simp [raw]⟩
  stop := by simp
  grade := by simp

theorem empty_eff : Eff B 0 (empty hm n d C P s) :=
  ⟨rfl,rfl,rfl,by simp [Graded.Small,empty,cleared]⟩

def back (f : X × Bool ↪ S) (i : S) : Option S :=
  match locate f i with
  | some (x,false) => some (f (x,true))
  | _ => some i

def both (C : ℕ) (nd : u.entries.Nodup) (sd : s.entries.Nodup) (hn : 0 < n) (hd : 0 < d)
    (f : X × Bool ↪ S) (g : Plain hm P X) : Graded hm n d C (P+1) s :=
  (first u s nd sd hn hd f g).append (Graded.wire hm n d C (P+1) s (back f))

theorem both_eff (f : X × Bool ↪ S) (g : Plain hm P X)
    (bits : EdgeBits m B (plainFactor g).cleared) :
    Eff B 2 (both C nd sd hn hd f g) := by
  apply Eff.append (j:=1) (k:=1)
  · refine ⟨rfl,rfl,rfl,?_⟩
    intro i h
    obtain rfl := List.mem_singleton.mp h
    exact stage_bits f g bits
  · exact ⟨rfl,rfl,rfl,Graded.wire_small _⟩

theorem both_run (f : X × Bool ↪ S) (g : Plain hm P X) (v : S → K hm) (x : X) :
    Layer.run (raw (both C nd sd hn hd f g).fs) v (f (x,false)) =
      applyStep (plainFactor g).raw (fun y => v (f (y,false))) x := by
  rw [both,run_append,Graded.wire_eval,back,locate_at]
  exact stored .. 

theorem both_idle (f : X × Bool ↪ S) (g : Plain hm P X) (v : S → K hm)
    (i : S) (miss : locate f i = none) :
    Layer.run (raw (both C nd sd hn hd f g).fs) v i = v i := by
  rw [both,run_append,Graded.wire_eval,back,miss]
  exact idle _ _ _ _ miss

end
end ThinMatmul.IntegralAlgebra.VectorBranch.Buffer
