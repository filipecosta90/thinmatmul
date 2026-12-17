import WindowCompiled
import VectorBranchSparse

/-! Construct each sparse interpolation column by enumerating the unique
residue class of each parent digit. This needs no equality test in the
localized algebra. -/
set_option autoImplicit false
set_option cleanup.letToHave false
set_option maxHeartbeats 1250000
set_option maxRecDepth 4900
namespace ThinMatmul.IntegralAlgebra.Recover
open VectorBranch
open MultiTensor (Tensor Restriction delta)
open PackedHistory (Batch Rank Active History)
open PackedRestriction (Siblings Node Tree)
open PackedBranch
attribute [local instance high] wired
variable {m P B I Q V D s t d a b c r p n u v : ℕ} {hm : 0 < m}
    {w : Batch} {R : Type} [DecidableEq R]

open Panel (indices indices_cover)
open BatchRestriction (Cell cells)
open Interpolate (prod Local)
open VectorBranch.Fork
open VectorBranch.Residue
namespace Direct

def channels (p u v : ℕ) : Digit p u v ≃ Fin ((p+2)*u+v) :=
  (Equiv.sumCongr finProdFinEquiv (Equiv.refl _)).trans finSumFinEquiv

def items (p u v : ℕ) := List.ofFn (channels p u v).symm
theorem items_nd (p u v : ℕ) : (items p u v).Nodup :=
  List.nodup_ofFn.mpr (channels p u v).symm.injective

theorem countHits (z : ℕ) (size : (p+1)*r = u+v)
    : ((items p u v).filter (fun y => decide (position y % r = z))).length ≤ (p+3)*(p+1) := by
  let l := (items p u v).filter (fun y => decide (position y % r = z))
  let live := l.toFinset
  change l.length ≤ _
  rw [← List.toFinset_card_of_nodup ((items_nd p u v).filter _)]
  have pos (y : Digit p u v) : position y < (p+1)*r := by
    rw [size]
    cases y <;> simp only [position] <;> omega
  have fits (y : Digit p u v) : position y / r < p+1 := by
    have hr : 0 < r := Nat.pos_of_ne_zero (fun e => by have := pos y; simp [e] at this)
    exact (Nat.div_lt_iff_lt_mul hr).mpr (pos y)
  let j := fun y : live => (channel y.val,(⟨position y.val/r,fits y.val⟩ : Fin (p+1)))
  have inj : Function.Injective j := by
    intro x y e
    have side : channel x.val = channel y.val := congrArg Prod.fst e
    have div : position x.val/r = position y.val/r := congrArg (fun z => z.2.val) e
    have eq (i : live) : position i.val % r = z := of_decide_eq_true (List.mem_filter.mp (List.mem_toFinset.mp i.property)).2
    apply Subtype.ext
    apply determine side
    have a := Nat.mod_add_div (position x.val) r
    have b := Nat.mod_add_div (position y.val) r
    rw [eq x,div] at a
    rw [eq y] at b
    exact a.symm.trans b
  simpa only [Fintype.card_coe,Fintype.card_prod,Fintype.card_fin] using Fintype.card_le_of_injective _ inj


def sparseMap {X Y : Type} (j : Y → X) (inj : Function.Injective j) (ys : X → List Y)
    (nd : ∀ x, (ys x).Nodup)
    (small : ∀ x, (ys x).length ≤ P)
    (F : Y → X → K hm) (all : ∀ y x, F y x ≠ 0 → y ∈ ys x) (h : ∀ y x, Bound (2^B) (F y x)) :
    VectorBranch.Circuit hm P B X Y F := by
  let g := fun y x => integral hm (F y x)
  let f := Circuit.sparseDigit (hm:=hm) j ys small g
  have eq : (fun y x => (h y x).choose) = g := by
    funext y x
    exact (extension hm).inj ((h y x).choose_spec.1.trans (lift (h y x)).1.symm)
  refine ⟨j,inj,[f],?_,rfl,?_⟩
  · simpa only [Circuit.sparse,eq] using (Circuit.sparse j inj ys nd all small h).bits
  · simpa only [Circuit.sparse,eq] using (Circuit.sparse j inj ys nd all small h).correct

def repeatDigit {X Y : Type} (F : Y → X → K hm)
    (c : VectorBranch.Circuit hm P B X Y F) (one : c.fs.length = 1) :
    (s : ℕ) → SeqCode P B s
      (fun (y : Fin s → Y) (x : Fin s → X) => prod (fun i => F (y i) (x i)))
  | 0 => SeqCode.routed (fun _ => Fin.elim0)
      (fun _ _ _ => funext fun i => Fin.elim0 i) (by
        intro y x
        have h : (Fin.elim0 : Fin 0 → X) = x := funext fun i => Fin.elim0 i
        simp [Interpolate.prod,delta,h]; rfl)
  | s+1 => by
    let d := repeatDigit F c one s
    have len : (c.pair d.cert).fs.length ≤ s+1 := by
      rw [Circuit.pair_length,one]
      have z : d.cert.fs.length ≤ s := d.property.2
      omega
    let e := SeqCode.ofRun (⟨c.pair d.cert,len⟩ : Run P B (s+1) _)
    refine (e.input (Circuit.digits Y s) (Circuit.digits Y s).injective
      (G:=fun y x => F (y 0) x.1 * prod (fun i => F (y i.succ) (x.2 i)))
      (fun _ _ => rfl)).output (Circuit.digits X s).symm ?_
    intro y x
    simp [Interpolate.prod,List.ofFn_succ,Circuit.digits]

def narrow (A : Active R w) (count : (p+2)*u+v = (p+1)*n)
    (size : (p+1)*r = u+v) (small : (p+3)*(p+1) ≤ P)
    (M : Fin 4 → Local (p+2) → Cell p n → K hm)
    (height : ∀ l y i, Bound (2^B) (M l y i))
    (off : ∀ (y : Digit p u v) (x : Cell p n), M (label y) (address y) x ≠ 0 →
      Residue.position y % r = x.2.val % r) :
    SeqCode P B w.s (fun (y : Child p u v A) (x : On (indices (cells p n) w.s)) =>
      prod (fun i => M (A.labels y.1 i) (y.2.val.1 i,y.2.val.2 i) (x.val i))) := by
  let j : Digit p u v ≃ Cell p n := (channels p u v).trans ((finCongr count).trans finProdFinEquiv.symm)
  let ys := fun (x : Cell p n) => (items p u v).filter (fun y => decide (position y % r = x.2.val % r))
  have room (x) : (ys x).length ≤ P := (countHits _ size).trans small
  let C := sparseMap j j.injective ys (fun _ => (items_nd ..).filter _)
    room (fun t x => M (label t) (address t) x)
    (fun y x h => List.mem_filter.mpr ⟨List.mem_ofFn.mpr ⟨_,(channels _ _ _).symm_apply_apply y⟩,
      decide_eq_true (off _ _ h)⟩) (fun _ _ => height ..)
  let D := (repeatDigit _ C rfl w.s).input code code_inj
    (G:=fun (y : Child p u v A) x =>
      prod (fun i => M (A.labels y.1 i) (y.2.val.1 i,y.2.val.2 i) (x i)))
    (by intro y x; simp only [label_code,address_code])
  exact D.output (full (indices_cover _)) (fun _ _ => rfl)


end Direct
end ThinMatmul.IntegralAlgebra.Recover
