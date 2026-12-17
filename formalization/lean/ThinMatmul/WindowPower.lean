import ThinMatmul.LayerRows
import ThinMatmul.SpareTensor
import ThinMatmul.GradedExpansionCutoff

/-!
# Tensor powers of a sequence of sparse steps

A move is one simultaneous choice of an incoming edge in every
factor. Each factor can use a different slot and edge. The plan
retains P as the per-factor bound and t as the number of factors.
-/
namespace ThinMatmul.WindowPower
open Lean.Grind ThinMatmul.Layer ThinMatmul.SpareCopies ThinMatmul.GradedExpansion
open ThinMatmul.WeightedRows (words)
universe u
variable {K : Type u} [CommRing K] {S : Type} {P : Nat}

def Tuple (S : Type) : Nat → Type
  | 0 => Unit
  | t+1 => S × Tuple S t

def entries : (t : Nat) → Tuple S t → List S
  | 0, _ => []
  | t+1, s => s.1 :: entries t s.2

theorem covered (all : Schedule S) (t : Nat) (s : Tuple S t) :
    entries t s ∈ words all.entries t := by
  induction t with
  | zero => exact List.mem_singleton.mpr rfl
  | succ t ih =>
    exact List.mem_flatMap.mpr ⟨s.1,all.covers _,List.mem_map.mpr ⟨_,ih s.2,rfl⟩⟩

def power (f : Op K S) : (t : Nat) → Op K (Tuple S t)
  | 0 => id
  | t+1 => kron f (power f t)

omit [CommRing K] in
theorem power_id (t : Nat) : power (K := K) (S := S) id t = id := by
  induction t with
  | zero => rfl
  | succ t ih => rw [power,ih]; rfl

theorem power_linear {f : Op K S} (hf : Linear f) (t : Nat) : Linear (power f t) := by
  induction t with
  | zero => exact ⟨fun _ _ => rfl,fun _ _ => rfl⟩
  | succ t ih => exact kron_linear hf ih

theorem power_comp (all : Schedule S) {f g : Op K S} (hf : Linear f) (hg : Linear g)
    (t : Nat) : power f t ∘ power g t = power (f ∘ g) t := by
  induction t with
  | zero => rfl
  | succ t ih =>
    rw [power,power,power]
    exact (kron_comp (r := f) (g := power g t) hg (power_linear hf t) all).trans
      (congrArg (kron (f ∘ g)) ih)

variable (p : Plan K S 1 P)

def allowed (j : Nat) : (t : Nat) → Tuple S t → Move P → Bool
  | 0, _, [] => true
  | _+1, s, a::e => p.allow j s.1 [a] && allowed j _ s.2 e
  | _, _, _ => false

def previous (j : Nat) : (t : Nat) → Tuple S t → Move P → Tuple S t
  | t+1, s, a::e => (p.prev j s.1 [a],previous j t s.2 e)
  | _, s, _ => s

def weight (j : Nat) : (t : Nat) → Tuple S t → Move P → K
  | t+1, s, a::e => p.mul j s.1 [a] * weight j t s.2 e
  | _, _, _ => 1

def plan (t : Nat) (stop : Nat → Tuple S t → Bool) : Plan K (Tuple S t) t P where
  stored := stop
  allow j := allowed p j t
  prev j := previous p j t
  mul j := weight p j t

def choices (j t : Nat) (s : Tuple S t) :=
  (words (Plan.letters P) t).filter (allowed p j t s)

def singles (j : Nat) (s : S) := (Plan.letters P).filter (fun a => p.allow j s [a])

omit [CommRing K] in
theorem single_edges (j : Nat) (s : S) :
    p.edges j s = (singles p j s).map (fun a => [a]) := by
  simp only [Plan.edges,words,singles,List.map_singleton]
  induction Plan.letters P with
  | nil => rfl
  | cons a l ih =>
    simp only [List.flatMap_cons,List.singleton_append,List.filter_cons]
    split <;> simp_all

omit [CommRing K] in
theorem next (j t : Nat) (s : Tuple S (t+1)) :
    choices p j (t+1) s =
      (singles p j s.1).flatMap fun a => (choices p j t s.2).map (a :: ·) := by
  unfold choices singles
  rw [words]
  generalize words (Plan.letters P) t = rest
  induction Plan.letters P with
  | nil => rfl
  | cons a l ih =>
    simp only [List.flatMap_cons,List.filter_append,List.filter_cons,ih]
    have head : ((rest.map (a :: ·)).filter (allowed p j (t+1) s)) =
        if p.allow j s.1 [a] then (rest.filter (allowed p j t s.2)).map (a :: ·) else [] := by
      clear ih
      induction rest with
      | nil => simp
      | cons b r h =>
        simp only [List.map_cons,List.filter_cons,allowed,h]
        by_cases e : p.allow j s.1 [a] = true <;> by_cases q : allowed p j t s.2 b = true <;> simp [e,q]
    rw [head]
    split <;> simp

end ThinMatmul.WindowPower
