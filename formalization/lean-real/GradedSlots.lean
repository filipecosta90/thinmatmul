import IntegralInitial
import IntegralSpareSteps
import ThinMatmul.WindowTape

/-! Moving integral programs between working layouts. Extra slots have
grade zero. A change of coordinates uses a single grade-zero step. -/
namespace ThinMatmul.IntegralAlgebra
open Layer WindowPower BudgetTransfer IntegralLayers SmoothOrders
noncomputable section
attribute [local instance] Lean.Grind.Semiring.natCast
variable {m C P n d N B H : ℕ} {hm : 0 < m} {S T : Type}

/-- A graded integral program on one physical array. -/
structure Graded (hm : 0 < m) (n d C P : ℕ) (s : Schedule S) where
  fs : StepList hm S P
  bs : List (Band S ℝ)
  law : Covered (raw fs) bs
  stop : ∀ b ∈ bs, b.hi ≤ (raw fs).length
  grade : ∀ b ∈ bs, GradeLaw n d C b s.entries

namespace Graded
variable {s : Schedule S}

def Small (x : Graded hm n d C P s) (B : ℕ) :=
  ∀ f ∈ cleared x.fs, EdgeBits m B f

def tape (x : Graded hm n d C P s) : Tape (K hm) P (fun _ : S => (0:ℝ)) where
  steps := raw x.fs
  inner := x.bs
  pay _ := false
  law := x.law.1
  ends := x.stop
  outer := by simp
  covered j hj _ := x.law.2 j hj

def append (x y : Graded hm n d C P s) : Graded hm n d C P s where
  fs := x.fs ++ y.fs
  bs := (x.tape.join y.tape).inner
  law := by
    rw [show raw (x.fs ++ y.fs) = (x.tape.join y.tape).steps from List.map_append]
    refine ⟨(x.tape.join y.tape).law, fun j hj => (x.tape.join y.tape).covered j hj ?_⟩
    by_cases h : j < (raw x.fs).length <;> simp [Tape.join,tape,h]
  stop := by
    rw [show raw (x.fs ++ y.fs) = (x.tape.join y.tape).steps from List.map_append]
    exact (x.tape.join y.tape).ends
  grade := by
    intro b hb
    rcases List.mem_append.mp hb with ha | ha
    · exact x.grade _ ha
    obtain ⟨a,hnew,rfl⟩ := List.mem_map.mp ha
    have e := y.grade a hnew
    generalize s.entries = l at *
    induction e with
    | zero l h => exact .zero _ h
    | array l ds few small law => exact .array _ ds few small law
    | append _ _ h₁ h₂ => exact .append h₁ h₂
    | perm _ eq h => exact .perm h eq

theorem cost (x y : Graded hm n d C P s) :
    budget (x.append y).bs = budget x.bs + budget y.bs := Tape.sum_join _ _

theorem Small.append {x y : Graded hm n d C P s} (hx : x.Small B) (hy : y.Small B) :
    (x.append y).Small B := by
  intro f hf
  rw [show cleared (x.append y).fs = cleared x.fs ++ cleared y.fs from List.map_append] at hf
  exact (List.mem_append.mp hf).elim (hx f) (hy f)


theorem transfer {a : Band S ℝ} {b : Band T ℝ} {l : List S} (f : S → T)
    (he : ∀ i, b.grade (f i) = a.grade i) (eq : b.τ = a.τ)
    (h : GradeLaw n d C a l) : GradeLaw n d C b (l.map f) := by
  induction h with
  | zero l h =>
    refine .zero _ ?_
    intro i hi
    obtain ⟨i,hi',rfl⟩ := List.mem_map.mp hi
    exact (he i).trans (h i hi')
  | array l ds few small law =>
    refine .array _ ds few (eq.symm ▸ small) ?_
    simpa only [List.map_map, Function.comp_def, he] using law
  | append _ _ h₁ h₂ => rw [List.map_append]; exact .append h₁ h₂
  | perm _ eq h => exact .perm h (eq.map f)

def copyBand (H : ℕ) (a : Band S ℝ) : Band (Fin H × S) ℝ :=
  ⟨a.lo,a.hi,a.τ,a.positive,fun i => a.grade i.2,a.charge⟩

def copies (H : ℕ) (x : Graded hm n d C P s) :
    Graded hm n d C P (Parallel.copies H s) where
  fs := Parallel.repeatSteps H x.fs
  bs := x.bs.map (copyBand H)
  stop := by
    intro b hb
    obtain ⟨a,ha,rfl⟩ := List.mem_map.mp hb
    simpa only [raw,List.length_map,Parallel.repeatSteps,copyBand] using x.stop a ha
  law := by
    constructor
    · intro b hb j f hf hj i
      obtain ⟨a,ha,rfl⟩ := List.mem_map.mp hb
      simp only [raw,Parallel.repeatSteps,List.getElem?_map] at hf
      cases e : x.fs[j]? with
      | none => simp [e] at hf
      | some g =>
        simp [e] at hf
        subst f
        have L := x.law.1 a ha j g.raw (by simp [raw,e]) hj i.2
        refine ⟨L.1,?_⟩
        intro u hu
        obtain ⟨v,hv,rfl⟩ := List.mem_map.mp hu
        obtain ⟨w,hw,rfl⟩ := List.mem_map.mp hv
        exact L.2 _ (List.mem_map.mpr ⟨w,hw,rfl⟩)
    · intro j hj
      obtain ⟨a,ha,act,pay⟩ := x.law.2 j (by
        simpa only [raw,List.length_map,Parallel.repeatSteps] using hj)
      exact ⟨_,List.mem_map.mpr ⟨a,ha,rfl⟩,act,pay⟩
  grade := by
    intro b hb
    obtain ⟨a,ha,rfl⟩ := List.mem_map.mp hb
    change GradeLaw _ _ _ _ ((Schedule.fin H).entries.flatMap _)
    induction (Schedule.fin H).entries with
    | nil => exact .zero _ (by simp)
    | cons i l ih =>
      rw [List.flatMap_cons]
      exact .append (transfer (Prod.mk i) (fun _ => rfl) rfl (x.grade a ha)) ih

def zeroCoeff (hm : 0 < m) (j : ℕ) : Coeff (extension hm).h (m : E m) j :=
  ⟨0,0,by rw [(extension hm).h.zero,Lean.Grind.Semiring.mul_zero]⟩

def embedStep (p : Layout S T) (g : Factor (extension hm).h (m : E m) S P) :
    Factor (extension hm).h (m : E m) T P where
  exponent := g.exponent
  rows z := match p.get z with
    | none => Row.single z (zeroCoeff hm g.exponent)
    | some i => (g.rows i).map p.put

def embedBand (p : Layout S T) (a : Band S ℝ) : Band T ℝ :=
  ⟨a.lo,a.hi,a.τ,a.positive,fun i => ((p.get i).map a.grade).getD 0,a.charge⟩

theorem placed (p : Layout S T) (a : Band S ℝ) (i : S) :
    (embedBand p a).grade (p.put i) = a.grade i := by simp [embedBand,p.read]


theorem embedGrade (p : Layout S T) (t : Schedule T) (hs : s.entries.Nodup)
    (ht : t.entries.Nodup) (a : Band S ℝ) (h : GradeLaw n d C a s.entries) :
    GradeLaw n d C (embedBand p a) t.entries := by
  let spare := t.entries.filter (fun u => (p.get u).isNone)
  have hf : Function.Injective p.put := fun i j e =>
    Option.some.inj ((p.read i).symm.trans ((congrArg p.get e).trans (p.read j)))
  have nd : ((s.entries.map p.put) ++ spare).Nodup := by
    refine List.Nodup.append (hs.map hf) (ht.filter _) (List.disjoint_left.mpr ?_)
    intro u hu hs'
    obtain ⟨i,_,rfl⟩ := List.mem_map.mp hu
    simp [spare,p.read] at hs'
  refine .perm (.append (transfer p.put (placed p a) rfl h) (.zero spare ?_))
    ((List.perm_ext_iff_of_nodup nd ht).mpr ?_)
  · intro i hi
    have e : p.get i = none := by simpa [spare] using (List.mem_filter.mp hi).2
    simp [embedBand,e]
  · intro i
    refine ⟨fun _ => t.covers _, fun hi => ?_⟩
    cases e : p.get i with
    | none => exact List.mem_append_right _ (List.mem_filter.mpr ⟨hi,by simp [e]⟩)
    | some j => exact List.mem_append_left _ (List.mem_map.mpr ⟨j,s.covers j,p.inv i j e⟩)

theorem embedLaw (p : Layout S T) (a : Band S ℝ) (x : Graded hm n d C P s)
    (ha : a ∈ x.bs) : (embedBand p a).Law (raw (x.fs.map (embedStep p))) := by
  intro j f hf hj i
  simp only [raw,List.getElem?_map] at hf
  cases e : x.fs[j]? with
  | none => simp [e] at hf
  | some g =>
    simp [e] at hf
    subst f
    cases h : p.get i with
    | none => simp [embedStep,Factor.raw,coeffs,Row.single,h]
    | some u =>
      rw [← p.inv i u h]
      have L := x.law.1 a ha j g.raw (by simp [raw,e]) hj u
      simp only [embedStep,Factor.raw,coeffs,p.read,Row.map,placed]
      refine ⟨L.1,?_⟩
      intro e he
      obtain ⟨v,hv,rfl⟩ := List.mem_map.mp he
      obtain ⟨w,hw,rfl⟩ := List.mem_map.mp hv
      rw [placed]
      exact L.2 _ (List.mem_map.mpr ⟨w,hw,rfl⟩)

def embed (p : Layout S T) (t : Schedule T) (hs : s.entries.Nodup)
    (ht : t.entries.Nodup) (x : Graded hm n d C P s) : Graded hm n d C P t where
  fs := x.fs.map (embedStep p)
  bs := x.bs.map (embedBand p)
  stop := by
    intro b hb
    obtain ⟨a,ha,rfl⟩ := List.mem_map.mp hb
    simpa only [raw,List.length_map,embedBand] using x.stop a ha
  law := by
    constructor
    · intro b hb
      obtain ⟨a,ha,rfl⟩ := List.mem_map.mp hb
      exact embedLaw p a x ha
    · intro j hj
      obtain ⟨a,ha,act,pay⟩ := x.law.2 j (by simpa only [raw,List.length_map] using hj)
      exact ⟨_,List.mem_map.mpr ⟨a,ha,rfl⟩,act,pay⟩
  grade := by
    intro b hb
    obtain ⟨a,ha,rfl⟩ := List.mem_map.mp hb
    exact embedGrade p t hs ht a (x.grade a ha)

theorem read (p : Layout S T) (fs : StepList hm S P) (v : T → K hm) :
    Layer.run (raw (fs.map (embedStep p))) v ∘ p.put = Layer.run (raw fs) (v ∘ p.put) := by
  induction fs generalizing v with
  | nil => rfl
  | cons g fs ih =>
    change Layer.run (raw (fs.map (embedStep p))) (applyStep (embedStep p g).raw v) ∘ p.put =
      Layer.run (raw fs) (applyStep g.raw (v ∘ p.put))
    rw [ih]
    apply congrArg (Layer.run (raw fs))
    funext i
    simp only [Function.comp_apply,applyStep,Factor.raw,embedStep,p.read]
    refine Eq.trans ?_ (Row.eval_map (g.raw i) p.put v); simp only [Factor.raw,coeffs,Row.map,List.map_map,Function.comp_def]

theorem Small.embed {x : Graded hm n d C P s} (h : x.Small B) (p : Layout S T)
    (t : Schedule T) (hs : s.entries.Nodup) (ht : t.entries.Nodup) :
    (x.embed p t hs ht).Small B := by
  intro f hf i u hu
  obtain ⟨v,hv,rfl⟩ := List.mem_map.mp hf
  obtain ⟨g,hg,rfl⟩ := List.mem_map.mp hv
  cases e : p.get i with
  | none =>
    simp only [embedStep,Factor.cleared,coeffs,Row.single,e,List.map_nil,List.mem_singleton] at hu
    subst u
    exact Height.zero _ _
  | some j =>
    simp only [embedStep,Factor.cleared,coeffs,e] at hu
    have bit := h _ (List.mem_map.mpr ⟨g,hg,rfl⟩) j
    rcases List.mem_cons.mp hu with rfl | hu
    · exact bit _ List.mem_cons_self
    obtain ⟨a,ha,rfl⟩ := List.mem_map.mp hu
    obtain ⟨z,hz,rfl⟩ := List.mem_map.mp ha
    exact bit _ (List.mem_cons_of_mem _ (List.mem_map.mpr ⟨z,hz,rfl⟩))


def wireFactor (hm : 0 < m) (P : ℕ) (f : S → Option S) :
    Factor (extension hm).h (m : E m) S P where
  exponent := 0
  rows i := match f i with
    | none => Row.single i (zeroCoeff hm 0)
    | some j => Row.single j (Coeff.idle _ _ _)

def wire (hm : 0 < m) (n d C P : ℕ) (s : Schedule S) (f : S → Option S) :
    Graded hm n d C P s where
  fs := [wireFactor hm P f]
  bs := [⟨0,1,1,by decide,fun _ => 0,fun _ => true⟩]
  stop := by intro b hb; obtain rfl := List.mem_singleton.mp hb; exact le_rfl
  grade := by intro b hb; obtain rfl := List.mem_singleton.mp hb; exact .zero _ (by simp)
  law := by
    constructor
    · intro b hb j g hg _ i
      obtain rfl := List.mem_singleton.mp hb
      obtain rfl := List.mem_singleton.mp (List.mem_of_getElem? hg)
      cases h : f i <;> simp [wireFactor,Factor.raw,coeffs,h,Row.single]
    · intro j hj
      change j < 1 at hj
      exact ⟨_,List.mem_singleton_self _,⟨Nat.zero_le _,hj⟩,rfl⟩

theorem wire_eval (f : S → Option S) (v : S → K hm) (i : S) :
    Layer.run (raw (wire hm n d C P s f).fs) v i = (f i).elim 0 v := by
  change ((wireFactor hm P f).raw i).eval v = _
  cases h : f i with
  | none =>
    change ((coeffs Coeff.raw ((wireFactor hm P f).rows i))).eval v = _
    simp only [wireFactor,h]
    exact (Row.eval_single i 0 v).trans (Lean.Grind.Semiring.zero_mul _)
  | some j =>
    simp only [Factor.raw,wireFactor,h]
    exact (Row.eval_single j 1 v).trans (Lean.Grind.Semiring.one_mul _)

theorem wire_small (f : S → Option S) : (wire hm n d C P s f).Small B := by
  intro g hg i e he
  obtain rfl := List.mem_singleton.mp hg
  cases h : f i with
  | none =>
    simp only [wireFactor,Factor.cleared,coeffs,h,Row.single,List.map_nil,List.mem_singleton] at he
    subst e
    exact Height.zero _ _
  | some j =>
    simp only [wireFactor,Factor.cleared,coeffs,h,Row.single,List.map_nil,List.mem_singleton] at he
    subst e
    change Height _ ((m:E m)^0) _
    erw [Lean.Grind.Semiring.pow_zero (m:E m)]
    exact fun i => (tower_one _ i).trans (Nat.two_pow_pos _)

end Graded

namespace Initial
open Population (ell)
open SingleRun.Spare (reserved)
open SpareCopies
variable {p t : ℕ} {gs : SingleRun.Lists} {W : needed n gs → ℕ}
  (R : Reserved n H (lengthAt n gs) p m W)

theorem uniqueCells (h : ℕ) (l : List (SpareCopies.Factor (K hm)))
    (nd : ∀ a ∈ l, a.rows.entries.Nodup) :
    (Layout.cellSchedule h l).entries.Nodup := by
  induction l with
  | nil => exact List.nodup_singleton _
  | cons a l ih =>
    exact Dense.distinct_pair _ _
      (Dense.distinct_pair _ _ (List.nodup_finRange _) (nd a List.mem_cons_self))
      (ih (fun z hz => nd z (List.mem_cons_of_mem _ hz)))

theorem unique (t : ℕ) :
    (Layout.cellSchedule (radius n) (rows R t)).entries.Nodup := by
  apply uniqueCells
  intro a ha
  obtain ⟨x,_,rfl⟩ := List.mem_map.mp (PackedFourier.X.bundle_mem _ ha)
  exact List.nodup_finRange _

def segment (hn : 513 ≤ n) (hu : d ≤ n^5) (fit : t*(n+1) ≤ d*ell n^2) :
    Graded R.1 n d 7 (width n) (Layout.cellSchedule (radius n) (rows R t)) :=
  ⟨execute R t,gradesFor R t,(grades_valid R t).1,(grades_valid R t).2.1,graded R t hn hu fit⟩


end Initial

namespace Graded
variable {s : Schedule S} {t : Schedule T}

def stage (x : Graded hm n d C P s) (p : Layout S T) (hs : s.entries.Nodup)
    (ht : t.entries.Nodup) (src : S → Option T) (dst : T → Option S) :
    Graded hm n d C P t :=
  (wire hm n d C P t (fun i => (p.get i).bind src)).append
    ((x.embed p t hs ht).append (wire hm n d C P t (fun j => (dst j).map p.put)))

theorem action (x : Graded hm n d C P s) (p : Layout S T) (hs : s.entries.Nodup)
    (ht : t.entries.Nodup) (src : S → Option T) (dst : T → Option S) (v : T → K hm) (j : T) :
    Layer.run (raw (x.stage p hs ht src dst).fs) v j =
      (dst j).elim 0 (Layer.run (raw x.fs) (fun i => (src i).elim 0 v)) := by
  let w := fun i => (p.get i).bind src
  have e : Layer.run (raw (wire hm n d C P t w).fs) v ∘ p.put = fun i => (src i).elim 0 v := by
    funext i
    simp only [Function.comp_apply,wire_eval,w,p.read,Option.bind_some]
  unfold stage
  simp only [show ∀ a b : Graded hm n d C P t,
      raw (a.append b).fs = raw a.fs ++ raw b.fs from fun _ _ => List.map_append,Layer.run_append]
  rw [wire_eval]
  cases d' : dst j with
  | none => rfl
  | some i =>
    exact congrFun ((read p x.fs (Layer.run (raw (wire hm n d C P t w).fs) v)).trans
      (congrArg (Layer.run (raw x.fs)) e)) i

theorem charges (x : Graded hm n d C P s) (p : Layout S T) (hs : s.entries.Nodup)
    (ht : t.entries.Nodup) (src : S → Option T) (dst : T → Option S) :
    let y := x.stage p hs ht src dst
    y.fs.length = x.fs.length+2 ∧ exponent y.fs = exponent x.fs ∧ budget y.bs = budget x.bs + 2 := by
  dsimp only [stage]
  rw [cost,cost]
  simp [append,embed,wire,exponent,budget,wireFactor,embedBand,embedStep,Function.comp_def,show (fun u : Band S ℝ => u.τ) = Band.τ from rfl]
  all_goals omega

theorem Small.stage {x : Graded hm n d C P s} (h : x.Small B)
    (p : Layout S T) (hs : s.entries.Nodup) (ht : t.entries.Nodup)
    (src : S → Option T) (dst : T → Option S) :
    (x.stage p hs ht src dst).Small B :=
  (wire_small _).append ((h.embed p t hs ht).append (wire_small _))

theorem Small.copies {x : Graded hm n d C P s} (h : x.Small B) (H : ℕ) : (x.copies H).Small B :=
  Parallel.edges H x.fs h

def empty (hm : 0 < m) (n d C P : ℕ) (s : Schedule S) : Graded hm n d C P s :=
  ⟨[],[],by simp [Covered,raw], by simp, by simp⟩

def chain (l : List (Graded hm n d C P s)) : Graded hm n d C P s :=
  l.foldr append (empty hm n d C P s)

theorem sums (l : List (Graded hm n d C P s)) :
    (chain l).fs.length = (l.map fun x => x.fs.length).sum ∧
    exponent (chain l).fs = (l.map fun x => exponent x.fs).sum ∧
    budget (chain l).bs = (l.map fun x => budget x.bs).sum := by
  induction l with
  | nil => exact ⟨rfl,rfl,rfl⟩
  | cons a l ih =>
    rw [show chain (a::l) = a.append (chain l) from rfl,cost]
    simp only [List.map_cons,List.sum_cons,ih.2.2,show (a.append (chain l)).fs =
      a.fs ++ (chain l).fs from rfl,List.length_append,ih.1,exponent,List.map_append,List.sum_append]
    exact ⟨trivial,congrArg (_ + ·) ih.2.1,trivial⟩

theorem chain_small (l : List (Graded hm n d C P s)) (h : ∀ x ∈ l, x.Small B) :
    (chain l).Small B := by
  induction l with
  | nil => simp [Small,chain,empty,cleared]
  | cons a l ih => exact (h a List.mem_cons_self).append (ih (fun y hy => h y (List.mem_cons_of_mem _ hy)))

theorem chain_eval (l : List (Graded hm n d C P s)) (v : S → K hm) :
    Layer.run (raw (chain l).fs) v = l.foldl (fun u x => Layer.run (raw x.fs) u) v := by
  induction l generalizing v with
  | nil => rfl
  | cons a l ih =>
    rw [show raw (chain (a::l)).fs = raw a.fs ++ raw (chain l).fs from List.map_append,
      Layer.run_append,ih]
    rfl

end Graded
end
end ThinMatmul.IntegralAlgebra

