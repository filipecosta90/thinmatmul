import RootArray
import PackedRows

/-! It suffices to load the three inputs of the initial transforms.
This file accounts for the entire initial program, including the
copies used to telescope the shears on the matrix leg. -/
namespace ThinMatmul.IntegralAlgebra.Graded
open Layer IntegralLayers WindowPower
noncomputable section
attribute [local instance] Lean.Grind.Semiring.natCast
variable {S : Type} {P Q m n d C B : ℕ} {hm : 0 < m} {s : Schedule S}
variable (le : P ≤ Q)

def widenStep (f : Factor (extension hm).h (m : E m) S P) :
    Factor (extension hm).h (m : E m) S Q where
  exponent := f.exponent
  rows j := ⟨(f.rows j).main,(f.rows j).extra,(f.rows j).fit.trans le⟩

/-- Raising the row capacity changes no coefficient, predecessor or grade. -/
def widen (x : Graded hm n d C P s) : Graded hm n d C Q s where
  fs := x.fs.map (widenStep le)
  bs := x.bs
  stop b hb := by simpa only [raw,List.length_map] using x.stop b hb
  grade := x.grade
  law := by
    constructor
    · intro b hb j f hf hj i
      simp only [raw,List.getElem?_map] at hf
      cases e : x.fs[j]? with
      | none => simp [e] at hf
      | some g =>
        simp [e] at hf
        subst f
        exact x.law.1 b hb j g.raw (by simp [raw,e]) hj i
    · intro j hj
      exact x.law.2 j (by simpa only [raw,List.length_map] using hj)

theorem widen_run (fs : StepList hm S P) (v : S → K hm) :
    Layer.run (raw (fs.map (widenStep le))) v = Layer.run (raw fs) v := by
  induction fs generalizing v with
  | nil => rfl
  | cons g fs ih =>
    change Layer.run (raw (fs.map (widenStep le))) (applyStep (widenStep le g).raw v) =
      Layer.run (raw fs) (applyStep g.raw v)
    rw [ih]
    rfl

theorem widen_pow (fs : StepList hm S P) :
    exponent (fs.map (widenStep le)) = exponent fs := by
  simp [exponent,Function.comp_def,widenStep]

theorem Small.widen {x : Graded hm n d C P s} (h : x.Small B) :
    (x.widen le).Small B := by
  intro f hf
  obtain ⟨a,ha,rfl⟩ := List.mem_map.mp hf
  obtain ⟨g,hg,rfl⟩ := List.mem_map.mp ha
  exact h _ (List.mem_map.mpr ⟨g,hg,rfl⟩)

end
end ThinMatmul.IntegralAlgebra.Graded

namespace ThinMatmul.IntegralAlgebra.Initial
open SmoothOrders (needed lengthAt Reserved reservation maxBits)
open Population (ell r)
open BudgetTransfer (GradeLaw bitCap)
open Layer WindowPower IntegralLayers
noncomputable section
attribute [local instance] Lean.Grind.Semiring.natCast
variable {m n d p H C L M : ℕ} {gs : SingleRun.Lists} {W : needed n gs → ℕ}
  (R : Reserved n H (lengthAt n gs) p m W)

def matrixRows (L n d : ℕ) :=
  Parallel.copies (stars L n d) (Schedule.fin (countSlots n d))

theorem matrixSize :
    (matrixRows L n d).size = BudgetTransfer.Packed.space L n d := by
  rw [matrixRows,Parallel.copies,Schedule.size_pair,Schedule.size_fin,Schedule.size_fin]
  unfold stars countSlots BudgetTransfer.Packed.space RunLoans.paddedSlots radius reserve
  ring

theorem raise {S : Type} {b : Band S ℝ} {l : List S} {J : ℕ}
    (h : GradeLaw n d J b l) (ge : J ≤ C) (pos : 0 < n) : GradeLaw n d C b l := by
  induction h with
  | zero l hx => exact .zero l hx
  | array l ds few small law =>
    exact .array l ds (few.trans (Nat.pow_le_pow_right pos ge)) small law
  | append _ _ h₁ h₂ => exact .append h₁ h₂
  | perm _ eq hyp => exact .perm hyp eq

def finalSteps (L C : ℕ) (hc : 110 ≤ C) (hn : 513 ≤ n) (hu : d ≤ n^5) :
    Graded R.1 n d C (width n) (matrixRows L n d) :=
  let x := rootCopies R L hn hu
  ⟨x.fs,x.bs,x.law,x.stop,fun b hb => raise (x.grade b hb) (by omega) (by omega)⟩

theorem final_cost (a : SingleRun.Three n d M) (hn : 513 ≤ n) (hm : M^2 ≤ n)
    (hd : n*r n*ell n ≤ d) (hu : d ≤ n^5) (hc : 110 ≤ C)
    {w : needed n a.lists → ℕ}
    (spec : Reserved n (2^maxBits n) (lengthAt n a.lists) p m w) :
    let f := finalSteps spec L C hc hn hu
    width n ≤ n^C ∧ f.fs.length ≤ n^C ∧ budget f.bs*ell n ≤ C*n ∧
    exponent f.fs ≤ bitCap n C ∧ f.Small (bitCap n C) := by
  obtain ⟨fan,len,wt,pow,ed⟩ := initial_bounds a hn hm hd hu hc spec
  refine ⟨fan,?_,?_,?_,Graded.Small.copies ed (stars L n d)⟩
  · simpa only [finalSteps,rootCopies,Graded.copies,Parallel.repeatSteps,List.length_map] using len
  · simpa only [finalSteps,rootCopies,Graded.copies,budget,List.map_map,Function.comp_def,Graded.copyBand] using wt
  · exact (Parallel.power _ _).trans_le pow

end
end ThinMatmul.IntegralAlgebra.Initial

namespace ThinMatmul.BudgetTransfer
open IntegralAlgebra IntegralLayers Layer WindowPower WeightedScan RealScores
open ShortListScale GroupedCopies GroupedRect.Combine StoppedList Transpose
open SmoothOrders MultiTensor SingleRun
open IntegralAlgebra.Initial (matrixRows MatrixSlot)
noncomputable section
variable {μ : ℕ}
attribute [local instance] Lean.Grind.Semiring.natCast
variable {n d I x y k L C m r P : ℕ} {a : Three n d μ} {A S : Type} {hm : 0 < m}

structure MatrixLoad (hm : 0 < m) (n d L C I x y : ℕ)
    (rows : Input I x y → MatrixSlot L n d → K hm) where
  J : Type
  [dj : DecidableEq J]
  layout : Unpadded.Layout J (MatrixSlot L n d)
  orig : layout.orig.size = I*(x*y)
  slots : layout.slots = matrixRows L n d
  key : J → Option (Input I x y)
  program : Graded hm n d C (n^C) (matrixRows L n d)
  correct : ∀ i, Layer.run (raw program.fs)
    ((extension hm).h.map ∘ PowerDigits.start layout key i) = rows i

attribute [instance] MatrixLoad.dj
variable {u : Input I x y → MatrixSlot L n d → K hm}

def MatrixLoad.finish {W : ℕ} (v : MatrixLoad hm n d L C I x y u)
    (f : Graded hm n d C (n^C) (matrixRows L n d))
    (port : Fin r → MatrixSlot L n d) (rows : Input I x y → Fin r → K hm)
    (run : ∀ i j, Layer.run (raw f.fs) (u i) (port j) = rows i j)
    (steps : v.program.fs.length + f.fs.length ≤ n^C)
    (wt : (budget v.program.bs + budget f.bs)*Population.ell n ≤ W) :
    First hm n d C (Packed.space L n d) I x y r rows W where
  J := v.J
  S := MatrixSlot L n d
  P := n^C
  layout := v.layout
  key := v.key
  X := (v.program.append f).fs
  port := port
  correct i j := by
    rw [show raw (v.program.append f).fs = raw v.program.fs ++ raw f.fs from List.map_append,
      Layer.run_append,v.correct]
    exact run i j
  orig := v.orig
  slots := by rw [v.slots,Initial.matrixSize]
  bands := (v.program.append f).bs
  covers := (v.program.append f).law
  last := by simpa only [raw,List.length_map] using (v.program.append f).stop
  grades := by rw [v.slots]; exact (v.program.append f).grade
  fan := le_rfl
  steps := List.length_append.trans_le steps
  weight := by rw [Graded.cost]; exact wt

structure VectorLoad (hm : 0 < m) (A T : Type) (rows : A → T → K hm) (P : ℕ) where
  S : Type
  [ds : DecidableEq S]
  slots : Schedule S
  nd : slots.entries.Nodup
  Q : ℕ
  le : P ≤ Q
  pos : Layout T S
  program : StepList hm S Q
  src : A → S
  correct : ∀ i, Layer.run (raw program)
    ((extension hm).h.map ∘ basis (src i)) ∘ pos.put = rows i

attribute [instance] VectorLoad.ds
namespace VectorLoad
variable {T : Type} {rows : A → T → K hm} (v : VectorLoad hm A T rows P)

def endSteps (fs : StepList hm T P) : StepList hm v.S v.Q :=
  v.program ++ (fs.map (Graded.widenStep v.le)).map (Graded.embedStep v.pos)

def finish (fs : StepList hm T P) (dst : Fin r → T) (data : A → Fin r → K hm)
    (run : ∀ i j, Layer.run (raw fs) (rows i) (dst j) = data i j) :
    Side hm A r data where
  S := v.S
  slots := v.slots
  nd := v.nd
  P := v.Q
  X := v.endSteps fs
  load := v.src
  port := v.pos.put ∘ dst
  correct i j := by
    let z := (extension hm).h.map ∘ basis (v.src i)
    rw [show raw (v.endSteps fs) = raw v.program ++ raw ((fs.map (Graded.widenStep v.le)).map
      (Graded.embedStep v.pos)) from List.map_append,Layer.run_append]
    have e := Graded.read v.pos (fs.map (Graded.widenStep v.le)) (Layer.run (raw v.program) z)
    rw [Graded.widen_run,show Layer.run (raw v.program) z ∘ v.pos.put = rows i from v.correct i] at e
    exact (congrFun e (dst j)).trans (run i j)


theorem end_size (fs : StepList hm T P) :
    (v.endSteps fs).length = v.program.length + fs.length ∧
    exponent (v.endSteps fs) = exponent v.program + exponent fs := by
  simp [endSteps,exponent,Graded.embedStep,Graded.widenStep,Function.comp_def]

def cost (d : ℕ) := Sparse.vectorCost v.slots v.Q (v.program.length + 2*d)

theorem end_small (fs : StepList hm T P) {B : ℕ}
    (h : ∀ f ∈ cleared v.program, EdgeBits m B f)
    (k : ∀ f ∈ cleared fs, EdgeBits m 0 f) :
    ∀ f ∈ cleared (v.endSteps fs), EdgeBits m B f := by
  intro f hf
  rw [show cleared (v.endSteps fs) = cleared v.program ++
    cleared ((fs.map (Graded.widenStep v.le)).map (Graded.embedStep v.pos)) from List.map_append] at hf
  rcases List.mem_append.mp hf with old|rest
  · exact h f old
  obtain ⟨g,hg,rfl⟩ := List.mem_map.mp rest
  obtain ⟨u,hu,rfl⟩ := List.mem_map.mp hg
  obtain ⟨a,ha,rfl⟩ := List.mem_map.mp hu
  intro i y hy
  cases e : v.pos.get i with
  | none =>
    simp only [Graded.embedStep,Factor.cleared,coeffs,Row.single,e,List.map_nil,List.mem_singleton] at hy
    subst y
    exact Height.zero _ _
  | some j =>
    simp only [Graded.embedStep,Factor.cleared,coeffs,e] at hy
    have bit := k _ (List.mem_map.mpr ⟨a,ha,rfl⟩) j
    have le : (2:ℕ)^0 ≤ 2^B := Nat.two_pow_pos _
    rcases List.mem_cons.mp hy with rfl | hy
    · exact (bit _ List.mem_cons_self).weaken le
    obtain ⟨r,hr,rfl⟩ := List.mem_map.mp hy
    obtain ⟨z,hz,rfl⟩ := List.mem_map.mp hr
    exact (bit _ (List.mem_cons_of_mem _ (List.mem_map.mpr ⟨z,hz,rfl⟩))).weaken le

end VectorLoad
end
end ThinMatmul.BudgetTransfer
