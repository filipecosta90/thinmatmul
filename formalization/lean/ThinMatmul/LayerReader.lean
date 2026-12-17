import ThinMatmul.LayerReaderPasses

/-!
# The two concrete reader maps of one batch

Evaluation followed by the split basis gives the first reader.
Transposed interpolation followed by the dual split basis gives
the second. The two passes fit the original reader dimension.
-/
namespace ThinMatmul.Layer.Reader
open Lean.Grind ThinMatmul.Panel ThinMatmul.Interpolate ThinMatmul.PackedDigit
open ThinMatmul.BatchRestriction ThinMatmul.DisjointRecovery
universe u
variable {K : Type u} [Field K] {s d m n p a b c r I V : Nat} {w : Labels s}
variable (hp : 0 < p) (size : (p+1)*r = b+c+a) (hb : 0 < b+r)


def input : Splitter K p (b+r) :=
  ⟨b,c+a,r,by omega,hb,sourceLength a b c,fun _ => rfl,
    Split.inputBasis hp size,Split.oldIn,inputMap a b c r,Split.input_entry hp size⟩

def output : Splitter K p (b+r+a) :=
  ⟨b+a,c,r,by omega,by omega,targetLength a b c,fun _ => rfl,
    Split.outputBasis hp size,Split.oldOut,outputMap a b c r,Split.output_entry hp size⟩

variable (q : Fin (m+n-1) → K) (distinct : Function.Injective q) (hm : 0 < m)

private theorem fitDigit (hm : 0 < m) : n ≤ m+n-1 := by omega

def evaluate (d : Nat) : Convolution K d m n where
  M := Power.evaluation q distinct
  place _ := Power.castWord (fitDigit hm)
  inj _ := Power.cast_injective _
  allow t x y := decide (firstTag x y = t.2.1)
  value := Interpolate.first q
  entry e x y z := by
    by_cases h : firstTag x y = e.1.2.1
    · simp only [Interpolate.first,h,decide_true,ite_true]
      rfl
    · simp [Interpolate.first,h,Semiring.mul_zero,Semiring.zero_mul]

def interpolate (d : Nat) : Convolution K d m n where
  M := Power.interpolation q distinct
  place := digitSum
  inj x _ _ := (sum_cancel x _ _).mp
  allow t x y := decide (secondTag x (digitSum x y) = t.2.2)
  value := Interpolate.second q
  entry e x y z := by
    by_cases h : secondTag x (digitSum x y) = e.1.2.2
    · simp only [Interpolate.second,h,decide_true,ite_true]
      rfl
    · simp [Interpolate.second,h,Semiring.mul_zero,Semiring.zero_mul]

variable (S : Selection w d m) (hn : 0 < n)
    (hg : 0 < copyCount I d m n) (hz : 0 < dotCount V p s)

def firstChain : Chain K (ChildY s p I V d m n) (RawY s p (b+r) I V d m n) :=
  chain (input hp size hb) (evaluate q distinct hm d) hp S hm hg hz hn

def secondChain : Chain K (ChildY s p I V d m n) (RawY s p (b+r+a) I V d m n) :=
  chain (output hp size hb) (interpolate q distinct d) hp S hm hg hz hn

theorem first_run (v : ChildY s p I V d m n → K)
    (i : RawY s p (b+r) I V d m n) (hi : i ∈ rawY s p (b+r) I V d m n) :
    (firstChain hp size hb q distinct hm S hn hg hz).eval v i =
    total (childY I V d m n hp w (sourceLength a b c))
      (fun x => firstMap S a b c r q x i * v x) :=
  run (input hp size hb) (evaluate q distinct hm d) hp S hm hg hz hn v i hi

theorem second_run (v : ChildY s p I V d m n → K)
    (i : RawY s p (b+r+a) I V d m n) (hi : i ∈ rawY s p (b+r+a) I V d m n) :
    (secondChain hp size hb q distinct hm S hn hg hz).eval v i =
    total (childY I V d m n hp w (targetLength a b c))
      (fun x => secondMap S a b c r q x i * v x) :=
  run (output hp size hb) (interpolate q distinct d) hp S hm hg hz hn v i hi

end ThinMatmul.Layer.Reader
