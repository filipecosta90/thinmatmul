import RawLook
import RawAdder

/-! At stage n retrieve a prefix by one search in the keys at that
stage. Only a hit starts a query into the bank of copies. -/
set_option autoImplicit false
set_option maxHeartbeats 850000
set_option maxRecDepth 5000
namespace ThinMatmul.RawPort
open Addressed Lean.Grind Std Transpose ScanCircuit WeightedScan GroupedRect
open BoundedBank (Allowed)
open PacketRecovery (Symbol symbols decode batchCost positions Position block batch_lt)
universe w v
variable {K : Type w} [Lean.Grind.CommRing K] {ok : K → Prop} {U I J : Type} (A : Safe ok U)
variable [DecidableEq I] [DecidableEq J] {F : Type v} [Lean.Grind.CommRing F] [LE F] [DecidableLE F]
  {γ R : F} {d B : Nat} (N : Network K J I) (s : I → F) {p M : ℕ}


theorem rec_val {α : Type} {a b : α} {D : Safe ok U}
    {f : ∀ z : α, a = z → (U → K) → K} (e : a = b) (x : D.Has (f a rfl)) :
    (Eq.rec (motive:=fun z h => D.Has (f z h)) x e).val = x.val := by cases e; rfl

def blockFee (M : ℕ) := M*(M+1+1)
def roundFee (M : ℕ) := blockFee M + (M+1) + 4
def scanFee (M : ℕ) := M*roundFee M+8

section
variable (d : Nat) (X : (U → K) → List J → K) (ins : ∀ w, A.Has (fun x => X x w))
    (safe : Allowed ok N.gates)

def layers (n : ℕ) (bank : State A p) (get : ∀ w, Read (ins w).val p)
    (g : RawCode N M) (size : ∀ j < n, (WeightedScan.keys N s d j).length ≤ M) :
    let t := A.scan_layers N s d X ins safe n
    Built t p (n*roundFee M) × (∀ w z, Read (t.result w z).val (p+n*roundFee M)) := by
  match n with
  | 0 =>
    rw [Safe.scan_layers,Nat.zero_mul]
    exact ⟨⟨bank,stay _,rfl⟩,fun _ z => get z⟩
  | n+1 =>
    rw [Safe.scan_layers,Nat.succ_mul n]
    dsimp only
    let b := A.scan_layers N s d X ins safe n
    let a := layers n bank get g (fun j hj => size j (by omega))
    let l := WeightedScan.keys N s d n
    let Y := fun x (q : List I × List J) j =>
      WeightedScan.layer N s d (X x) n q.1 (j::q.2)
    let e := b.dest.calls l N Y (fun _ _ _ => b.result _ _) safe
    let c := calls b.dest l N Y (fun _ _ _ => b.result _ _) safe a.1.state g
      (fun _ _ _ => a.2 _ _)
    have h : l.length ≤ M := size n (by omega)
    have bound : l.length*(M+1+1) ≤ blockFee M := Nat.mul_le_mul_right _ h
    have room : l.length*(M+1+1) + (l.length+1) + 4 ≤ roundFee M :=
      Nat.add_le_add_right (Nat.add_le_add bound (Nat.add_le_add_right h _)) _
    refine ⟨⟨c.1.state.widen (by omega),Carry.widen (chain a.1.keep c.1.keep) (by omega),a.1.inputs.trans c.1.inputs⟩,?_⟩
    intro w z
    let formula (o : Option I) (x : U → K) : K :=
      match o with
      | none => 0
      | some i => lookup (w.dropLast,z) (fun _ => 0) (l.map fun key =>
          (key,N.eval (Y x key))) i
    cases hlast : id w.getLast? with
    | none =>
      change w.getLast? = _ at hlast
      simp only [id,opt_nil hlast]
      erw [rec_val (D:=e.dest) (f:=fun o _ => formula o) hlast.symm]
      exact (c.1.state.zero.spend 4).widen (q:=p+(n*roundFee M+roundFee M)) (by omega)
    | some i =>
      change w.getLast? = _ at hlast
      simp only [id,opt_cons hlast]
      erw [rec_val (D:=e.dest) (f:=fun o _ => formula o) hlast.symm]
      let y := look e.dest l (fun x q => N.eval (Y x q)) e.result (w.dropLast,z) i c.1.state
        (fun j hj => c.2 j hj i)
      exact (y.spend 4).widen (q:=p+(n*roundFee M+roundFee M)) (by omega)

def scan (i : ℕ) (bank : State A p) (get : ∀ w, Read (ins w).val p)
    (g : RawCode N M) (size : ∀ j < d, (WeightedScan.keys N s d j).length ≤ M) (le : d ≤ M) :
    Block A (fun x => runStart N s d (X x) i) (A.scan N s d X ins safe i) p (scanFee M) := by
  let a := layers A N s d (fun x z => X x (turn (d-i) z))
    (fun t => ins _) safe d (bank.widen (q:=p+4) (by omega)) (fun t => (get _).spend 4) g size
  have low := Nat.mul_le_mul_right (roundFee M) le
  unfold Safe.scan
  dsimp only
  refine ⟨⟨a.1.state.widen (by unfold scanFee;omega),Carry.widen a.1.keep
    (by unfold scanFee;omega),a.1.inputs⟩,?_⟩
  intro w
  exact ((a.2 (turn i w) []).spend 4).widen (by unfold scanFee;omega)
end
end ThinMatmul.RawPort
