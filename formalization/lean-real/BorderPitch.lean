import BorderAccounts
import BorderRestart

/-! A group on the coarse grid. Unfunded predecessors emit no
histories. The output key, three rounded sizes, incoming and outgoing
tensor and copy multiplicity are all determined by this data. -/
set_option autoImplicit false
set_option maxHeartbeats 1300000
noncomputable section
namespace ThinMatmul.Border
open Grid Real
open scoped Classical
universe l
variable {K : Type l} [Field K] {I : Type} {B : ℕ} {v u : Box}

structure Pitch (v u : Box) where
  s : ℕ
  S : Fin 3 → Series s
  keep : Fin 3 → List Bool → Bool
  start : ∀ j, (S j).sizes 0 = v
  away : ∀ j, (S j).sizes s = u
  initial : ∀ j, (S j).output [] = j
  H : Box
  secure : ∀ j, ∀ b ∈ (S j).selected (keep j), (S j).Axes H b

def component (v : Box) (o : I → Fin 3) (R : Tensor K) (i : I) :=
  (physical K v (o i)).prod R

namespace Pitch
variable (p : Pitch v u) (U : Stack I) (o : I → Fin 3)

def packet (B : ℕ) : Group p.s I (Key 1 B) where
  series i := p.S (o i)
  H _ := p.H
  L _ := p.H
  keep i b := if Series.Funded p.H (U.dots i) then p.keep (o i) b else false
  key z := label 1 B ((p.S (o z.1)).output z.2)
    ((p.S (o z.1)).deliver (U.dots z.1) p.H p.H z.2)

def result (B : ℕ) := (p.packet U o B).reached U lengths

def Fits (B : ℕ) := ∀ i ∈ U.keys, Series.Funded p.H (U.dots i) →
  ∀ b ∈ (p.S (o i)).selected (p.keep (o i)), ∀ k,
    logb 2 ((p.S (o i)).deliver (U.dots i) p.H p.H b k) ≤ B

theorem paths (i : I) (b : List Bool) :
    b ∈ (p.packet U o B).paths i ↔
    Series.Funded p.H (U.dots i) ∧ b ∈ (p.S (o i)).selected (p.keep (o i)) := by
  by_cases fund : Series.Funded p.H (U.dots i)
  · simp [Group.paths,packet,fund]
  simp [Group.paths,packet,fund,Series.selected]

theorem price (B : ℕ) (test : Key 1 B → ℝ)
    (pos : ∀ j, 0 ≤ test j) (bound : ∀ j, test j ≤ 1) :
    gamma*U.paid ((p.packet U o B).back test) ≤
      (p.result U o B).paid test + U.keys.length*(expense p.H:ℝ) := by
  refine Group.payable _ _ _ _ ?_ test pos bound
  intro i _ b hb
  obtain ⟨fund,hb⟩ := (p.paths U o i b).mp hb
  exact (p.secure _ b hb).send fund _

variable {p U o}
namespace Fits
variable (cap : p.Fits U o B)
include cap

theorem key (i : I) (hi : i ∈ U.keys) (b : List Bool)
    (fund : Series.Funded p.H (U.dots i))
    (hb : b ∈ (p.S (o i)).selected (p.keep (o i))) :
    lengths ((p.packet U o B).key (i,b)) = (p.S (o i)).coarse (U.dots i) p.H b := by
  funext k
  exact Grid.read ((p.secure _ b hb).delivery fund k) (cap i hi fund b hb k)

theorem play (R : Tensor K) :
    Deg (U.full (component v o R)) ((p.result U o B).full (component u Prod.fst R)) := by
  refine Group.transfer (p.packet U o B) _ _ _ (fun _ => R) _ ⟨?_,?_,?_,fun _ _ => le_rfl⟩
  · intro i _
    change Deg _ ((physical K ((p.S (o i)).sizes 0) ((p.S (o i)).output [])).prod R)
    rw [p.start,p.initial]
    exact Deg.refl _
  · rintro ⟨i,b⟩ _ _
    change Deg ((physical K ((p.S (o i)).sizes p.s) ((p.S (o i)).output b)).prod R) _
    rw [p.away]
    exact Deg.refl _
  rintro ⟨i,b⟩ e _ k
  obtain ⟨hi,hb⟩ := ((p.packet U o B).edge U i b).mp e
  obtain ⟨fund,hb⟩ := (p.paths U o i b).mp hb
  change lengths ((p.packet U o B).key (i,b)) k ≤ _
  rw [cap.key _ hi b fund hb]
  exact (Grid.coarse ((p.secure _ b hb).delivery fund k)).1

end Fits
end Pitch
end ThinMatmul.Border
