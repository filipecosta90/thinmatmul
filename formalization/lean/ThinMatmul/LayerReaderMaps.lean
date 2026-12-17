import ThinMatmul.LayerReaderWords

/-!
# Independent reader dots and word sums

After selecting the copy and residual dot number, the sum over a
reader is a sum over its live split columns and its new dot word.
The convolution coefficient depends only on the latter and the
proposed held word. The split coefficient depends on the column.
-/
namespace ThinMatmul.Layer.Reader
open Lean.Grind ThinMatmul.Panel ThinMatmul.Interpolate ThinMatmul.PackedDigit
open ThinMatmul.BatchRestriction ThinMatmul.DisjointRecovery
universe u
variable {K : Type u} [Field K] {s d m n p L I V : Nat} {w : Labels s}

structure Convolution (K : Type u) [Field K] (d m n : Nat) where
  M : Power.Square K (m+n-1)
  place : Digits d m → Digits d n → Digits d (m+n-1)
  inj : ∀ h, Function.Injective (place h)
  allow : Triple → Digits d m → Digits d n → Bool
  value : Address d m n → Digits d m → Digits d n → K
  entry : ∀ e h y z,
    prod (fun i => M.mat (e.2 i) (place h y i)) *
      (if allow e.1 h y then z else 0) = value e h y * z

variable (A : Splitter K p L) (C : Convolution K d m n)
    (hp : 0 < p) (S : Selection w d m)

abbrev G (I d m n : Nat) := Fin (copyCount I d m n)
abbrev Z (V p s : Nat) := Fin (dotCount V p s)

def point (g : G I d m n) (z : Z V p s) (x : Child s d m p) (y : Digits d n) :
    ChildY s p I V d m n :=
  ((g,x.1),(z,y,x.2.1),x.2.2)

def weight (u : Word s (Cell p L)) (x : Child s d m p) :=
  prod (fun i => A.value (S.code x.1 i) (Splitter.atPos S x i) (u i))

def coefficient (x : ChildY s p I V d m n) (i : RawY s p L I V d m n) : K :=
  (if x.1.1 = i.1.1 ∧ x.2.1.1 = i.2.1 then C.value i.1.2 x.1.2 x.2.1.2.1 else 0)
    * weight A S i.2.2 (x.1.2,x.2.1.2.2,x.2.2)

def inner (v : ChildY s p I V d m n → K) (g : G I d m n) (z : Z V p s)
    (e : Address d m n) (x : Child s d m p) : K :=
  total (indices (Schedule.fin n) d) (fun y => C.value e x.1 y * v (point g z x y))

theorem reorder (v : ChildY s p I V d m n → K) (i : RawY s p L I V d m n) :
    total (childY I V d m n hp w A.bound) (fun x => coefficient A C S x i * v x) =
      total (childrenList hp w A.bound d m)
        (fun x => weight A S i.2.2 x * inner C v i.1.1 i.2.1 i.1.2 x) := by
  let h := indices (Schedule.fin m) d
  let y := indices (Schedule.fin n) d
  let j := dots hp s w
  let l := axes s (A.bound ∘ w)
  let eval := fun g a z u t k => coefficient A C S ((g,a),(z,u,t),k) i * v ((g,a),(z,u,t),k)
  simp only [childY,outputs,returned,childrenList,total_cross]
  let block := fun g => total h (fun a => total (List.finRange (dotCount V p s))
    (fun z => total y (fun u => total j (fun t => total l (fun k => eval g a z u t k)))))
  refine Eq.trans (show total _ block = block i.1.1 from ?_) ?_
  · refine Eq.trans ?_ (BatchRestriction.select _ (List.nodup_finRange _) i.1.1
      (List.mem_finRange _) block)
    apply total_congr
    intro g _
    by_cases e : i.1.1 = g
    · rw [ite_eq_left e]
    · simp [block,eval,coefficient,e,Ne.symm e,Semiring.zero_mul,total_zero]
  unfold block
  apply total_congr
  intro a _
  let part := fun z => total y (fun u => total j (fun t => total l
    (fun k => eval i.1.1 a z u t k)))
  refine Eq.trans (show total _ part = part i.2.1 from ?_) ?_
  · refine Eq.trans ?_ (BatchRestriction.select _ (List.nodup_finRange _) i.2.1
      (List.mem_finRange _) part)
    apply total_congr
    intro z _
    by_cases e : i.2.1 = z
    · rw [ite_eq_left e]
    · simp [part,eval,coefficient,e,Ne.symm e,Semiring.zero_mul,total_zero]
  unfold part
  rw [exchange]
  apply total_congr
  intro t _
  rw [exchange]
  apply total_congr
  intro k _
  rw [inner,← BatchRestriction.pull]
  apply total_congr
  intro u _
  simp only [eval,coefficient,point,and_self,ite_true]
  grind

end ThinMatmul.Layer.Reader
