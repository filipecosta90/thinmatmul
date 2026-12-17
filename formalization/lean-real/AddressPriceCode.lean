import WindowSelectWidth
import WindowRecordClass

/-! A syntax of reversible address operations, interpreted on the
actual typed coordinates. Leaves are structural permutations, integer
splits and short ordinal lookups. There is no constructor that invokes
a supplied relabelling or a supplied equivalence at unit price. -/
set_option autoImplicit false
set_option maxHeartbeats 1500000
set_option maxRecDepth 5000
namespace ThinMatmul.LiveCap.Inventory.Address
open PackedBranch (Job Layout)
open PackedBranch.Parallel (Method)
open IntegralAlgebra (K)
open PackedHistory (Rank)
open BlockVariance (Move)
open ReaderSwap (Digit)
open Cascade.Compile (Poly)
variable {m s n k : ℕ} {hm : 0 < m} {j : Job} {a : RunClock.Config}
  {u : Method (K hm) j} {e : Stamp} {es : List Stamp}
  {X Y Z : Type} {b c d : ℕ}

def scan (v : ℕ) := 64*(v+1)^4
def cells (s : ℕ) := 32*(s+1)
def row (s p : ℕ) := (s+1)*(p+8)
def ceiling (n : ℕ) := scan ((n^2+1)*(n^2+1)*(n^94+1))

def stash (X Y Z W U : Type) : (X × Y) × (Z × U) × W ≃ X × ((Y × Z) × U) × W where
  toFun y := (y.1.1,(((y.1.2,y.2.1.1),y.2.1.2),y.2.2))
  invFun y := ((y.1,y.2.1.1.1),(y.2.1.1.2,y.2.1.2),y.2.2)
  left_inv _ := rfl
  right_inv _ := rfl

def bankShift {s : ℕ} {X Y : Type} {w v : Fin s → ℕ} (k : ℕ)
    (S : Y ≃ Fields v × Pending s n k es) :
    (X × Fields w) × Pending s n k es × Fields v ≃ X × Y × Fields w where
  toFun x := (x.1.1,S.symm (x.2.2,x.2.1),x.1.2)
  invFun x := ((x.1,x.2.2),(S x.2.1).2,(S x.2.1).1)
  left_inv _ := by simp
  right_inv _ := by simp

/-- A typed reversible circuit. Products are mixed-radix joins/splits.
A tuple costs one pass through the positions. The two root shuffles
use the supplied forward and inverse permutation arrays. -/
inductive Code : {X Y : Type} → (X ≃ Y) → ℕ → Type 1
  | id (X : Type) : Code (Equiv.refl X) 1
  | cast {X Y : Type} (e : X = Y) : Code (Equiv.cast e) 1
  | fin {b c : ℕ} (e : b = c) : Code (finCongr e) 1
  | swap (X Y : Type) : Code (Equiv.prodComm X Y) 1
  | assoc (X Y Z : Type) : Code (Equiv.prodAssoc X Y Z) 1
  | axes (X Y Z W : Type) : Code (shiftAxes (A:=X) (B:=Y) (C:=Z) (D:=W)) 1
  | shifted (X Y Z W : Type) : Code (shiftResult (A:=X) (B:=Y) (C:=Z) (D:=W)) 1
  | store (X Y Z W U : Type) : Code (stash X Y Z W U) 1
  | unit (s : ℕ) : Code (Numeral.deck s []).code 1
  | split (b c : ℕ) : Code (combine (b:=b) (c:=c)) 4
  | move (t : Move) : Code (Numeral.move t).code (scan (ReaderSwap.mass t.second t.n))
  | old {m : ℕ} {hm : 0 < m} {j : Job} (u : Method (K hm) j) (w : ℕ) :
      Code (live u w) (scan ((j.p+2)*(j.p+2)*(w+1)))
  | new {m : ℕ} {hm : 0 < m} {j : Job} (u : Method (K hm) j) (q : Bool) (w : ℕ) :
      Code (spent u q w) (scan ((j.p+2)*(j.p+2)*(w+1)))
  | initial (s n k : ℕ) (es : List Stamp) :
      Code (pop (s:=s) (n:=n) (k:=k) (es:=es)) (cells s)
  | renew (s n k : ℕ) (es : List Stamp) (X : Type) (w : Fin s → ℕ) :
      Code (bankShift (X:=X) (w:=w) k (pop (n:=n) (es:=es))) (cells s)
  | peel {m : ℕ} {hm : 0 < m} {j : Job} {u : Method (K hm) j} {a : RunClock.Config}
      {e : Stamp} (s n k : ℕ) (es : List Stamp) (r : Match a e u) :
      Code (slot (s:=s) (n:=n) (k:=k) (es:=es) r) (cells s)
  | incoming {m s : ℕ} {hm : 0 < m} {j : Job} (X : Type)
      (l : Layout s j) (u : Method (K hm) j) (w : Fin s → ℕ) :
      Code (prepare X l u w) (cells s)
  | outgoing {m s : ℕ} {hm : 0 < m} {j : Job} (X : Type)
      (l : Layout s j) (u : Method (K hm) j) (w : Fin s → ℕ) (h : Rank j.batch) :
      Code (release X l u w h) (cells s)
  | symm {X Y : Type} {e : X ≃ Y} {c : ℕ} : Code e c → Code e.symm c
  | seq {X Y Z : Type} {e : X ≃ Y} {f : Y ≃ Z} {c d : ℕ} :
      Code e c → Code f d → Code (e.trans f) (c+d+1)
  | both {X Y Z W : Type} {e : X ≃ Y} {f : Z ≃ W} {c d : ℕ} :
      Code e c → Code f d → Code (Equiv.prodCongr e f) (c+d+1)
  | array {s : ℕ} {X : Fin s → Type} {w : Fin s → ℕ}
      (e : ∀ i, X i ≃ Fin (w i)) {c : ℕ} (g : ∀ i, Code (e i) c) :
      Code (tuple s (Z:=X) (w:=w) e) (row s c)
  | weaken {X Y : Type} {e : X ≃ Y} {c d : ℕ} : Code e c → c ≤ d → Code e d

def Built (e : X ≃ Y) (p : ℕ) := Nonempty (Code e p)

namespace Built
variable {e : X ≃ Y} {f : Y ≃ Z}

theorem up (a : Built e c) (h : c ≤ d) : Built e d :=
  a.map (fun g => g.weaken h)
theorem inv (a : Built e c) : Built e.symm c := a.map Code.symm
theorem seq (a : Built e c) (b : Built f d) : Built (e.trans f) (c+d+1) :=
  a.elim fun x => b.map fun y => x.seq y
theorem both {U : Type} {f : Z ≃ U} (a : Built e c) (b : Built f d) :
    Built (Equiv.prodCongr e f) (c+d+1) := a.elim fun x => b.map fun y => x.both y
theorem pairing {e : X ≃ Fin b} {f : Y ≃ Fin k} (a : Built e c) (b : Built f d) :
    Built (pair e f) (c+d+6) :=
  (a.both b).seq ⟨.split ..⟩
theorem tup {X : Fin s → Type} {w : Fin s → ℕ} (e : ∀ i, X i ≃ Fin (w i))
    (h : ∀ i, Built (e i) c) :
    Built (tuple s (Z:=X) (w:=w) e) (row s c) :=
  ⟨.array e fun i => Classical.choice (h i)⟩

end Built
end ThinMatmul.LiveCap.Inventory.Address
