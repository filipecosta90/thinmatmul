import ColumnIndices
import ColumnXChain
import BodyColumns

/-! Encode a matrix as a product of prime-power Fourier matrices.
The code permits independent input and output permutations and one
scalar. The numerator of the common scalar is a natural number. -/
namespace ThinMatmul.IntegralAlgebra.ColumnX
open Initial (radius reserve width)
open SpareCopies
open Population (ell)
open SingleRun.Spare (reserved)
open IntegralLayers (exponent raw)
open WindowPower (budget)
open PackedFourier.X (join join_onto)
section
attribute [local instance] Lean.Grind.Semiring.natCast
variable {m n D N b k : ℕ} {hm : 0 < m} {B S T : Type}

open BodyColumns (hit)
open BodyColumns.Action (Entry)
open Classical
variable {U : Type} {w k' f f' : ℕ} {ok : U → Prop}

def pairCoord (l r : List (Axis hm)) : coords l × coords r ≃ coords (l++r) :=
  { toFun := fun a => Initial.Replay.merge l r a.1 a.2
    invFun := Initial.Replay.separate l r
    left_inv := fun a => Initial.Replay.separate_merge l r a.1 a.2
    right_inv := by
      intro a
      obtain ⟨x,y,rfl⟩ := join_onto l r a
      rw [← Initial.Replay.merge_eq,Initial.Replay.separate_merge] }

theorem hit_pair (l r : List (Axis hm)) (x : coords l) (y : coords r) :
    hit (hm:=hm) (join l r x y) = PackedFourier.X.combine l r (hit x) (hit y) := by
  funext z
  obtain ⟨i,j,rfl⟩ := join_onto _ _ z
  rw [PackedFourier.X.combine_at]
  simp only [hit,join_eq]
  split_ifs <;> simp_all only [Lean.Grind.Semiring.one_mul,Lean.Grind.Semiring.zero_mul] <;> grind

structure Code (hm : 0 < m) (n k f : ℕ) (ok : U → Prop) (place : U → S) (M : U → S → K hm) where
  fs : List (Axis hm)
  tests : Initial.Replay.Decisions fs
  good : Good n fs
  len : fs.length = f
  source : S ≃ coords fs
  target : S ≃ coords fs
  scalar : Entry hm k
  value : ∃ z : ℕ, z ≤ m^k ∧ scalar.cleared = (z:E m)
  exact_at : ∀ i, ok i → ∀ j, scalar.raw * tensor fs (hit (source (place i))) (target j) = M i j

namespace Code
variable {a : U → S} {c : U → T} {F : U → S → K hm} {G : U → T → K hm}

@[macro_inline] def times (x : Code hm n k f ok a F) (y : Code hm n k' f' ok c G) :
    Code hm n (k+k') (f+f') ok (fun i => (a i,c i)) (fun i j => F i j.1 * G i j.2) where
  fs := x.fs ++ y.fs
  tests := x.tests.append y.tests
  good _ h := (List.mem_append.mp h).elim (x.good _) (y.good _)
  len := by rw [List.length_append,x.len,y.len]
  source := (x.source.prodCongr y.source).trans (pairCoord _ _)
  target := (x.target.prodCongr y.target).trans (pairCoord _ _)
  scalar := x.scalar.times y.scalar
  value := by
    obtain ⟨u,hu,eu⟩ := x.value
    obtain ⟨v,hv,ev⟩ := y.value
    refine ⟨u*v,(Nat.mul_le_mul hu hv).trans_eq (pow_add _ _ _).symm,?_⟩
    change x.scalar.cleared * y.scalar.cleared = _
    rw [eu,ev,Lean.Grind.Semiring.natCast_mul]
  exact_at := by
    intro i hi j
    change x.scalar.raw*y.scalar.raw * tensor (x.fs++y.fs)
      (hit (Initial.Replay.merge x.fs y.fs (x.source (a i)) (y.source (c i))))
      (Initial.Replay.merge x.fs y.fs (x.target j.1) (y.target j.2)) = _
    rw [Initial.Replay.merge_eq,hit_pair,PackedFourier.X.tensor_at,← x.exact_at _ hi,← y.exact_at _ hi]
    grind

@[macro_inline] def revalue (x : Code hm n k f ok a F) {F' : U → S → K hm}
    (eq : ∀ i, ok i → ∀ j, F i j = F' i j) : Code hm n k f ok a F' :=
  { x with exact_at := fun i hi j => (x.exact_at i hi j).trans (eq i hi j) }

def unit (hm : 0<m) (n : ℕ) (ok : U → Prop) :
    Code hm n 0 0 ok (fun _ => ()) (fun _ _ => 1) where
  fs := []
  tests := .nil
  good _ h := (List.not_mem_nil h).elim
  len := rfl
  source := Equiv.refl _
  target := Equiv.refl _
  scalar := IntegralLayers.Coeff.idle _ _ _
  value := ⟨1,by simp,by
    change (m:E m)^0 = ((1:ℕ):E m)
    rw [Lean.Grind.Semiring.pow_zero,Lean.Grind.Semiring.natCast_one]⟩
  exact_at := by
    intro i _ j
    change (1:K hm) * hit (hm:=hm) (S:=coords ([] : List (Axis hm))) () j = 1
    have h (z : coords ([] : List (Axis hm))) : hit (hm:=hm) z z = 1 := by simp [hit]
    exact (congrArg (fun u : K hm => 1*u) (h ())).trans (Lean.Grind.Semiring.mul_one _)

theorem volume_eq (x : Code hm n k f ok a F) (s : List S) (nd : s.Nodup) (all : ∀ i, i ∈ s) :
    volume x.fs = s.length := by
  let _ := Fintype.ofList s all
  let z := x.source.trans (numbering x.fs x.good)
  have e : Finset.univ = s.toFinset :=
    Finset.ext fun i => ⟨fun _ => List.mem_toFinset.mpr (all i),fun _ => Finset.mem_univ _⟩
  have h := Fintype.card_congr z
  rw [Fintype.card_fin,Fintype.card,e,List.toFinset_card_of_nodup nd] at h
  exact h.symm

end Code

section CRT
variable (ds : List (Fourier.Digit (K hm))) (ok : Fourier.compatible ds)
    (size : Fourier.modulus ds = w)

def crt : Fin w ≃ coords (Fourier.factors ds) :=
  letI := (Initial.Replay.Decisions.base ds).coordEq
  let f := Fourier.encode ds
  let g := fun z => ((List.finRange (Fourier.modulus ds)).find? (fun i => decide (f i=z))).getD
    ⟨0,Fourier.modulus_pos ds⟩
  have h (i) : g (f i) = i := by
    have e : ((List.finRange (Fourier.modulus ds)).find? (fun j => decide (f j=f i))).isSome := by
      exact List.find?_isSome.mpr ⟨i,List.mem_finRange _,by simp⟩
    unfold g
    generalize hf : List.find? _ _ = o at e ⊢
    cases o with
    | none => contradiction
    | some j =>
      have r := List.find?_some hf
      have e' : f j = f i := of_decide_eq_true r
      exact Fourier.encode_inj ds ok e'
  (finCongr size.symm).trans ⟨f,g,h,fun z => by
    obtain ⟨i,rfl⟩ := Fourier.encode_onto ds ok z
    exact congrArg f (h i)⟩

theorem crt_at (i j : Fin w) :
    tensor (Fourier.factors ds) (hit (crt ds ok size i)) (crt ds ok size j) =
      Fourier.entry (Fourier.root ds) j i := by
  subst w
  change tensor (Fourier.factors ds) (hit (Fourier.encode ds i)) (Fourier.encode ds j) = _
  rw [← Fourier.composite ds ok,Fourier.F]
  refine Eq.trans ?_ (MultiTensor.pick (List.finRange _) (List.nodup_finRange _)
    i (List.mem_finRange _) (fun z => Fourier.entry (Fourier.root ds) j z))
  change Panel.total _ _ = Panel.total _ _
  apply Panel.total_congr
  intro z _
  simp only [hit,Function.comp_apply,MultiTensor.delta,(Fourier.encode_inj ds ok).eq_iff]
  exact Lean.Grind.CommSemiring.mul_comm ..

def flip (w : ℕ) : Fin w ≃ Fin w :=
  ⟨Fourier.J,Fourier.J,Fourier.J_J,Fourier.J_J⟩

end CRT

end
end ThinMatmul.IntegralAlgebra.ColumnX

