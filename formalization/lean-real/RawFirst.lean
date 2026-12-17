import RawSelected
import TraceBudget

/-! Executable installation of the three boundary maps of the first
network. The two coordinates of a batch are split by quotient and
remainder. A product key is optional and a saved address is obtained
by a list probe followed by traversal of the tuple of length t. -/
set_option autoImplicit false
set_option cleanup.letToHave false
set_option maxHeartbeats 500000
set_option maxRecDepth 5400
namespace ThinMatmul.RawPort
open Addressed Transpose ScanCircuit WeightedScan WindowPower Layer GroupedRect
open GroupedRect.Combine GroupedCopies IntegralList FiniteFormula StoppedList
open Cascade.Compile (Poly)
universe w v
variable {K : Type w} [Lean.Grind.CommRing K]
  {I x y k r u v P t : ℕ}
  {J S : Type} [DecidableEq S] [DecidableEq J] [DecidableEq (Tuple S t)]
  {A : Type v} [Lean.Grind.Field A] [LE A] [DecidableLE A]
  [LT A] [Std.LawfulOrderLT A] [Std.IsLinearOrder A] [Lean.Grind.OrderedRing A] {γ R : A}

def chooseLimit (M : ℕ) := M + (M+1)*32 + (M+1)^2*8 + 64

def networkFee (M : ℕ) := chooseFee M (chooseLimit M)

theorem networkFee_poly {f : ℕ → ℕ} (h : Poly f) : Poly (fun n => networkFee (f n)) := by
  have c := Poly.constant
  have a := h.add (c 1)
  have b := (((h.add (a.mul (c 32))).add ((a.power 2).mul (c 8))).add (c 64))
  have z := (b.add (c 16)).add ((h.add b).add b)
  exact ((z.add (c 64)).power 2).add (z.add (c 1))

def firstPlus (a : Unpadded.Layout J S) (fs : List (Step K S P)) (bs : List (Band S A))
    (ports : Ports J S K I x y k r t)
    (n : Nat) (c : Code K γ R t) (hr : 0 < R) (cap : Bounded bs n γ R)
    (last : ∀ b ∈ bs, b.hi ≤ fs.length) (hv : 0 < v)
    (ok : K → Prop)
    (edges : ∀ f ∈ fs, ∀ i, ∀ e ∈ (f i).main :: (f i).extra, ok e.2)
    (dec : Decoders ok c) (M : ℕ)
    (tab : TableSupply ok a fs bs n c edges dec (u*v) M)
    (key : ∀ w, Read (ports.key w) M)
    (cache : (cacheSlots bs a.slots t γ n).length ≤ M) (count : t ≤ M) (arrays : u*v ≤ M) :
    FirstRun (Addressed.first (u:=u) a fs bs ports n c hr cap last hv ok edges dec).val
      (networkFee M) := by
  unfold Addressed.first networkFee
  dsimp only
  have size : (u*v+1)^2 ≤ (M+1)^2 := Nat.pow_le_pow_left (Nat.succ_le_succ arrays) _
  let table := cacheSlots bs a.slots t γ n
  apply selected (L:=chooseLimit M) (M:=M) _ _ _ _ _ _ _ _ _ _ _ _ _ tab
  · intro i w
    let g := key w
    let pick := (Copies.major hv i,Copies.minor hv i)
    exact ⟨(g.out.1.map (fun j => (pick,j)), g.out.2 + (u*v+1)^2*8+16),
      by rw [g.hit],by
        have := g.fee
        dsimp only [chooseLimit]
        omega⟩
  · intro p
    exact ⟨(Copies.combine p.1 p.2,(u*v+1)^2*8+16),rfl,by dsimp only [chooseLimit];omega⟩
  · intro i
    let row := table.get i
    exact ⟨((row.1,entries t row.2),(i.val+1)*16+(t+1)*16),rfl,by
      have le : i.val < table.length := i.isLt
      have small : table.length ≤ M := cache
      dsimp only [chooseLimit]
      omega⟩

def first (a : Unpadded.Layout J S) (fs : List (Step K S P)) (bs : List (Band S A))
    (ports : Ports J S K I x y k r t)
    (n : Nat) (c : Code K γ R t) (hr : 0 < R) (cap : Bounded bs n γ R)
    (last : ∀ b ∈ bs, b.hi ≤ fs.length) (hv : 0 < v)
    (ok : K → Prop)
    (edges : ∀ f ∈ fs, ∀ i, ∀ e ∈ (f i).main :: (f i).extra, ok e.2)
    (dec : Decoders ok c) (M : ℕ)
    (tab : TableSupply ok a fs bs n c edges dec (u*v) M)
    (key : ∀ w, Read (ports.key w) M)
    (cache : (cacheSlots bs a.slots t γ n).length ≤ M) (count : t ≤ M) (arrays : u*v ≤ M) :
    RawCode (Addressed.first (u:=u) a fs bs ports n c hr cap last hv ok edges dec).val
      (networkFee M) :=
  (firstPlus a fs bs ports n c hr cap last hv ok edges dec M tab key cache count arrays).code

end ThinMatmul.RawPort
