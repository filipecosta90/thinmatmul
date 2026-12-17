import BodyColumns
import RootLinear

/-!
# Sparse integral maps between scheduled vector spaces

Rows outside the source or target schedule play no role. The entry
map puts the source coordinates at distinct target positions. Thus a
smaller program may run inside the next program's space. All stages
here have denominator exponent zero.
-/
namespace ThinMatmul.IntegralAlgebra.VectorBranch
open MultiTensor (delta)
open IntegralLayers (raw cleared exponent)
open Panel (total total_congr)
open BodyColumns (along along_eval along_bits)
open BodyColumns.Action (extend extend_bits extend_run pad pad_image)
noncomputable section
open Classical
variable {m P b : ℕ} {hm : 0 < m} {X Y Z S T : Type}

abbrev On (xs : List X) := {x // x ∈ xs}

/-- The map sends basis vector y to the column F y. -/
structure Circuit (hm : 0 < m) (P b : ℕ) (X Y : Type) (F : Y → X → K hm) where
  entry : Y → X
  inj : Function.Injective entry
  fs : StepList hm X P
  bits : ∀ g ∈ cleared fs, EdgeBits m b g
  scale : exponent fs = 0
  correct : ∀ y x, Layer.run (raw fs) (delta (entry y)) x = F y x

abbrev Program (hm : 0 < m) (P b : ℕ) {X Y : Type}
    (dst : List X) (src : List Y) (F : Y → X → K hm) :=
  Circuit hm P b (On dst) (On src) (fun y x => F y.val x.val)

theorem scale_run {L : Type} [Lean.Grind.CommRing L]
    (fs : List (Layer.Step L X P)) (v : X → L) (c : L) (x : X) :
    Layer.run fs (fun i => c*v i) x = c*Layer.run fs v x := by
  induction fs generalizing v with
  | nil => rfl
  | cons f fs ih =>
    have e : Layer.applyStep f (fun i => c*v i) = fun i => c*Layer.applyStep f v i := by
      funext i
      let r := f i
      change total (r.main::r.extra) (fun z => z.2 * (c * v z.1)) =
        c * total (r.main::r.extra) (fun z => z.2 * v z.1)
      rw [Panel.through_total _ _ (c * ·) (Lean.Grind.Semiring.left_distrib _)]
      exact total_congr _ (fun _ _ => by grind)
    change Layer.run fs (Layer.applyStep f (fun i => c*v i)) x = _
    rw [e,ih]
    rfl

theorem same_delta {L : Type} [Lean.Grind.CommRing L] {e d : DecidableEq X}
    (x y : X) : @delta X L _ e x y = @delta X L _ d x y := by
  by_cases h : x = y <;> simp [delta,h]

namespace Circuit
variable {F : Y → X → K hm} {G : Z → Y → K hm}
    (c : Circuit hm P b X Y F)

theorem run [DecidableEq X] (y : Y) (x : X) :
    Layer.run (raw c.fs) (delta (c.entry y)) x = F y x := by
  refine Eq.trans ?_ (c.correct y x)
  exact congrArg (fun v => Layer.run (raw c.fs) v x)
    (funext fun z => same_delta _ _)

def route (hm : 0 < m) (P b : ℕ) (j : Y → X) (inj : Function.Injective j) :
    Circuit hm P b X Y (fun y => delta (j y)) :=
  ⟨j,inj,[],by simp [cleared],rfl,fun _ _ => rfl⟩

def eq {F' : Y → X → K hm} (h : ∀ y x, F y x = F' y x) : Circuit hm P b X Y F' :=
  { c with correct := fun y x => (c.correct y x).trans (h y x) }

def input {F' : Z → X → K hm} (j : Z → Y) (inj : Function.Injective j)
    (h : ∀ z x, F (j z) x = F' z x) : Circuit hm P b X Z F' :=
  ⟨c.entry ∘ j,c.inj.comp inj,c.fs,c.bits,c.scale,fun z x => (c.correct _ _).trans (h z x)⟩

def output {F' : Y → T → K hm} (e : X ≃ T)
    (h : ∀ y x, F y x = F' y (e x)) : Circuit hm P b T Y F' where
  entry := e ∘ c.entry
  inj := e.injective.comp c.inj
  fs := c.fs.map (extend e)
  bits := extend_bits _ _ c.bits
  scale := by simpa only [exponent,List.map_map,Function.comp_def,extend] using c.scale
  correct := by
    intro y z
    obtain ⟨x,rfl⟩ := e.surjective z
    have eq : delta ((e ∘ c.entry) y) = pad e (hm:=hm) (delta (c.entry y)) := by
      funext v
      obtain ⟨w,rfl⟩ := e.surjective v
      rw [pad_image _ e.injective]
      simp [delta]
    rw [eq,extend_run _ e.injective,pad_image _ e.injective,c.correct,h]

theorem apply_sum (xs : List Y) (nd : xs.Nodup) (all : ∀ y, y ∈ xs)
    (v : Y → K hm) (x : X) :
    Layer.run (raw c.fs) (pad c.entry v) x = total xs (fun y => v y * F y x) := by
  have load : pad c.entry v = fun z => total xs (fun y => v y * delta (c.entry y) z) := by
    funext z
    by_cases h : ∃ y, c.entry y = z
    · obtain ⟨y,rfl⟩ := h
      rw [pad_image _ c.inj]
      refine Eq.trans (MultiTerminal.reverse_pick xs nd y (all y) v).symm ?_
      exact total_congr _ fun _ _ => by simp [delta,c.inj.eq_iff]
    · rw [pad,dite_eq_right h]
      exact (Panel.total_zero xs).symm.trans (total_congr _ fun y _ => by
        simp [delta,show c.entry y ≠ z from fun e => h ⟨_,e⟩,Lean.Grind.Semiring.mul_zero])
  rw [load,Initial.run_total _ _ (fun y z => v y * delta (c.entry y) z)]
  exact total_congr _ (fun y _ => by rw [scale_run,c.correct])

theorem pad_delta (j : Y → X) (hinj : Function.Injective j) (y : Y) :
    delta (j y) = pad j (hm:=hm) (delta y) := by
  funext z
  by_cases h : ∃ y, j y = z
  · obtain ⟨w,rfl⟩ := h
    rw [pad_image _ hinj]
    simp [delta,hinj.eq_iff]
  · simp [delta,show j y ≠ z from fun e => h ⟨_,e⟩,pad,h]

def after (g : Circuit hm P b Y Z G) (ys : List Y) (nd : ys.Nodup) (all : ∀ y, y ∈ ys) :
    Circuit hm P b X Z (fun z x => total ys fun y => G z y * F y x) where
  entry := c.entry ∘ g.entry
  inj := c.inj.comp g.inj
  fs := g.fs.map (extend c.entry) ++ c.fs
  bits := by
    intro f hf
    rw [cleared,List.map_append] at hf
    exact (List.mem_append.mp hf).elim (extend_bits _ _ g.bits f) (c.bits f)
  scale := by
    simp only [exponent,List.map_append,List.sum_append,List.map_map,Function.comp_def,extend]
    exact (congrArg₂ (· + ·) g.scale c.scale).trans rfl
  correct := by
    intro z x
    rw [Function.comp_apply,pad_delta _ c.inj,raw,List.map_append,Layer.run_append]
    change Layer.run (raw c.fs)
      (Layer.run (raw (g.fs.map (extend c.entry))) (pad c.entry (delta (g.entry z)))) x = _
    rw [extend_run _ c.inj,funext (g.correct z),c.apply_sum ys nd all]

variable {J : T → S → K hm}
def pair (g : Circuit hm P b S T J) :
    Circuit hm P b (X × S) (Y × T) (fun y x => F y.1 x.1 * J y.2 x.2) where
  entry y := (c.entry y.1,g.entry y.2)
  inj := fun _ _ h => Prod.ext (c.inj (congrArg Prod.fst h)) (g.inj (congrArg Prod.snd h))
  fs := c.fs.map (along Prod.fst (fun t i => (i,t.2))) ++
    g.fs.map (along Prod.snd (fun t j => (t.1,j)))
  bits := by
    intro f hf
    rw [cleared,List.map_append] at hf
    exact (List.mem_append.mp hf).elim (along_bits _ _ _ c.bits f) (along_bits _ _ _ g.bits f)
  scale := by
    simp only [exponent,List.map_append,List.sum_append,List.map_map,Function.comp_def,along]
    exact (congrArg₂ (· + ·) c.scale g.scale).trans rfl
  correct := by
    rintro ⟨y,t⟩ ⟨x,s⟩
    let v : X × S → K hm := @delta _ _ _ (fun a b => Classical.propDecidable (a = b)) (c.entry y,g.entry t)
    let fs := c.fs.map (along Prod.fst (fun z i => (i,z.2)) (T:=X × S))
    let gs := g.fs.map (along Prod.snd (fun z j => (z.1,j)) (T:=X × S))
    have ex (z : S) : Layer.run (raw fs) v (x,z) = F y x * delta (g.entry t) z := by
      unfold fs
      rw [along_eval _ _ (fun i => (i,z)) (fun _ => rfl) (fun _ => rfl)]
      have point : (fun i => v (i,z)) = fun i => delta (g.entry t) z * delta (c.entry y) i := by
        funext i
        by_cases d : c.entry y = i <;> by_cases e : g.entry t = z <;>
          simp [v,delta,d,e,Lean.Grind.Semiring.zero_mul,Lean.Grind.Semiring.mul_zero,
            Lean.Grind.Semiring.one_mul]
      rw [point,scale_run,c.correct,Lean.Grind.CommSemiring.mul_comm]
    change Layer.run (raw (fs ++ gs)) v (x,s) = F y x * J t s
    rw [raw,List.map_append,Layer.run_append]
    change Layer.run (raw gs) (Layer.run (raw fs) v) (x,s) = _
    unfold gs
    rw [along_eval _ _ (fun j => (x,j)) (fun _ => rfl) (fun _ => rfl),
      funext ex,scale_run,g.correct]

end Circuit

open PackedDigit (cross)

def split {xs : List X} {ys : List Y} : On (cross xs ys) ≃ On xs × On ys where
  toFun t := (⟨t.1.1,(MultiTensor.member t.2).1⟩,⟨t.1.2,(MultiTensor.member t.2).2⟩)
  invFun t := ⟨(t.1.val,t.2.val),MultiTensor.mem_pair t.1.property t.2.property⟩
  left_inv _ := rfl
  right_inv _ := rfl

theorem attached (ys : List Y) (f : Y → K hm) :
    total ys.attach (fun y => f y.val) = total ys f := by
  unfold total
  rw [show (fun y : On ys => f y.val) = f ∘ Subtype.val from rfl,
    ← List.map_map,List.attach_map_subtype_val]

namespace Program
variable {xs : List X} {ys : List Y} {zs : List Z} {ss : List S} {ts : List T}
    {F : Y → X → K hm} {G : Z → Y → K hm} {J : T → S → K hm}

def route (hm : 0 < m) (P b : ℕ) [DecidableEq X] (j : Y → X)
    (ok : ∀ y ∈ ys, j y ∈ xs)
    (inj : ∀ u ∈ ys, ∀ v ∈ ys, j u = j v → u = v) :
    Program hm P b xs ys (fun y => delta (j y)) :=
  (Circuit.route hm P b (fun y : On ys => (⟨j y,ok _ y.property⟩ : On xs))
    (fun u v h => Subtype.ext (inj _ u.property _ v.property (congrArg Subtype.val h)))).eq
    (by intro y x; simp [delta,Subtype.ext_iff])

def comp (c : Program hm P b xs ys F) (g : Program hm P b ys zs G) (nd : ys.Nodup) :
    Program hm P b xs zs (fun z x => total ys (fun y => G z y * F y x)) :=
  (c.after g ys.attach nd.attach (List.mem_attach _)).eq
    fun z x => attached ys (fun y => G z.val y * F y x.val)

def prod (c : Program hm P b xs ys F) (g : Program hm P b ss ts J) :
    Program hm P b (cross xs ss) (cross ys ts) (fun y x => F y.1 x.1 * J y.2 x.2) :=
  ((c.pair g).input (split (xs:=ys) (ys:=ts)) split.injective
    (F':=fun y x => F y.val.1 x.1.val * J y.val.2 x.2.val) (fun _ _ => rfl)).output
      split.symm (fun _ _ => rfl)

end Program
end
end ThinMatmul.IntegralAlgebra.VectorBranch
