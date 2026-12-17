import WindowMany
import WindowStages

/-! Finite inversion for relabellings. The inverse on the unused
complement is none. Explicit equivalences need no search. -/
set_option autoImplicit false
set_option cleanup.letToHave false
namespace ThinMatmul.IntegralAlgebra.Recover
open BodyColumns.Action (extend)
open IntegralLayers (Factor Coeff)
open ChainRows (locate locate_at locate_some)
attribute [local instance high] wired
attribute [local instance] Lean.Grind.Semiring.natCast
variable {m P : ℕ} {hm : 0 < m} {X Y : Type}

def probe [DecidableEq X] (xs : List Y) (j : Y → X) (x : X) :=
  xs.find? (fun y => decide (j y = x))

theorem probe_some [DecidableEq X] {xs : List Y} {j : Y → X} {x : X} {y : Y}
    (h : probe xs j x = some y) : j y = x :=
  by
    unfold probe at h
    have a := List.find?_some h
    exact of_decide_eq_true a

theorem probe_hit [DecidableEq X] {xs : List Y} {j : Y → X} {x : X} {y : Y}
    (h : y ∈ xs) (e : j y = x) : ∃ z, probe xs j x = some z := by
  cases d : probe xs j x with
  | some z => exact ⟨z,rfl⟩
  | none =>
    have neg := (List.find?_eq_none.mp d) y h
    simp [e] at neg

theorem probe_locate [DecidableEq X] (xs : List Y) (all : ∀ y, y ∈ xs) (j : Y ↪ X) :
    probe xs j = locate j := by
  funext x
  cases h : locate j x with
  | none =>
    cases k : probe xs j x with
    | none => rfl
    | some y =>
      have e : j y = x := probe_some k
      rw [← e,locate_at] at h
      contradiction
  | some y =>
    have e := locate_some j x y h
    obtain ⟨z,hz⟩ := probe_hit (all y) e
    exact hz.trans (congrArg some (j.injective ((probe_some hz).trans e.symm)))

def enlarge (j : Y → X) (inverse : X → Option Y)
    (f : Factor (extension hm).h (m:E m) Y P) :
    Factor (extension hm).h (m:E m) X P where
  exponent := f.exponent
  rows x := match inverse x with
    | some y => (f.rows y).map j
    | none => Layer.Row.single x (Coeff.integral _ _ _ 0)

theorem enlarge_eq (j : Y ↪ X) (inverse : X → Option Y) (h : inverse = locate j) :
    enlarge (P:=P) (hm:=hm) j inverse = extend j := by
  subst inverse
  funext f
  unfold enlarge extend
  congr 1
  funext x
  simp only [locate]
  by_cases e : ∃ i, j i = x <;> simp [e]

theorem enlarge_equiv (e : Y ≃ X) :
    enlarge (P:=P) (hm:=hm) e (fun i => some (e.symm i)) = extend e := by
  apply enlarge_eq e.toEmbedding
  funext x
  obtain ⟨i,rfl⟩ := e.surjective x
  rw [Equiv.symm_apply_apply]
  exact (locate_at e.toEmbedding _).symm

end ThinMatmul.IntegralAlgebra.Recover
