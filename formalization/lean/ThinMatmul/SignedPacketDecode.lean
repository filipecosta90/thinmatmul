import ThinMatmul.SignedPacket

/-!
An explicit signed decoder and its transpose for every packet mask.
Both are compared to the coefficient formulas used in the scan
identities. Transposition negates one copy of each output and
reverses the very same addition circuit.
-/
namespace ThinMatmul.SignedPacket
open Lean.Grind ThinMatmul.PacketRecovery ThinMatmul.Transpose
open ThinMatmul.RecursivePacket ThinMatmul.RecursivePacket.Compile
universe u
variable {I C J : Type} {K : Type u} [CommRing K] {w d D : Nat}

abbrev DecoderProgram (w d D : Nat) := Adder (Port (Fin w)) (Symbol d D)

def gather (pick : Fin (4*w) → Symbol d D) (good : Nat → Bool)
    (t : Port (Fin (4*w))) : Option (Symbol d D) :=
  if t.2 then none else if good (pick t.1).1.val then some (pick t.1) else none

def program (p : Plan w) (pick : Fin (4*w) → Symbol d D) (good : Nat → Bool) :
    DecoderProgram w d D := rebase (gather pick good) (compile p)

theorem program_cost (p : Plan w) (pick : Fin (4*w) → Symbol d D) (good : Nat → Bool) :
    (program p pick good).cost ≤ 2*p.cost :=
  Nat.le_trans (rebase_cost _ _) (compile_cost _)

theorem program_eq (p : Plan w) (pick : Fin (4*w) → Symbol d D) (good : Nat → Bool)
    (x : Symbol d D → K) :
    value ((program p pick good).eval x) = decode (p.coefficients pick) good x := by
  rw [program,rebase_eval,compile_eval,Plan.decode_eval]
  apply congrArg p.eval
  funext j
  simp [value,gather,route,masked]
  split <;> grind

def ports (l : List I) := l.flatMap (fun i => [(i,false),(i,true)])
def signed (y : I → K) (j : Port I) := if j.2 then 0-y j.1 else y j.1

theorem ports_length (l : List I) : (ports l).length = 2*l.length := by
  induction l with
  | nil => rfl
  | cons a l ih => simp [ports] at *; omega

theorem ports_pairing (l : List I) (y : I → K) (v : Port I → K) :
    pairing (ports l) (signed y) v = pairing l y (value v) := by
  induction l with
  | nil => rfl
  | cons i l ih =>
    simp only [ports,List.flatMap_cons,List.cons_append,List.nil_append,pairing,
      List.map_cons,List.sum_cons] at *
    rw [ih]
    simp [signed,value]
    grind

def forward (c : DecoderProgram w d D) (x : Symbol d D → K) := value (c.eval x)
def backward (c : DecoderProgram w d D) (y : Fin w → K) :=
  c.reverse (ports (List.finRange w)) (signed y)

/-- One subtraction per recovered symbol in each direction. -/
def forwardCost (c : DecoderProgram w d D) := c.cost + w
def backwardCost (c : DecoderProgram w d D) :=
  c.reverseCost (ports (List.finRange w)) + w

theorem reverse_eq (c : DecoderProgram w d D) (C : Decoder K w d D) (good : Nat → Bool)
    (ok : ∀ x, forward c x = decode C good x) (y : Fin w → K) :
    backward c y = reverseDecode C good y := by
  funext i
  have e := (reverseDecode_pairing C good (basis i) y).symm
  rw [← ok] at e
  have h := c.reverse_pairing (symbols d D) (symbols_nodup _ _) (ports (List.finRange w))
    (basis i) (signed y)
  rw [ports_pairing] at h
  have eq := h.trans e
  rw [pairing_swap, pairing_basis (symbols d D) (symbols_nodup _ _),
    pairing_swap, pairing_basis (symbols d D) (symbols_nodup _ _)] at eq
  exact eq

structure Signed (C : Decoder K w d D) (good : Nat → Bool) (c : DecoderProgram w d D) : Prop where
  compute : ∀ x, forward c x = decode C good x
  transpose : ∀ y, backward c y = reverseDecode C good y
  additions : forwardCost c ≤ 193*w
  reverse : backwardCost c ≤ 387*w

theorem signed_of (c : DecoderProgram w d D) (C : Decoder K w d D) (good : Nat → Bool)
    (cost : c.cost ≤ 192*w) (ok : ∀ x, forward c x = decode C good x) :
    Signed C good c := by
  refine ⟨ok,reverse_eq c C good ok,?_,?_⟩
  · unfold forwardCost; omega
  · rw [backwardCost,Adder.reverse_cost,ports_length,List.length_finRange]
    omega

theorem signed_zero (good : Nat → Bool) :
    Signed (K := K) (w := w) (d := d) (D := D) (fun _ _ => 0) good (.finish (fun _ => none)) := by
  apply signed_of _ _ _ (Nat.zero_le _)
  intro x
  funext i
  have h (l : List (Symbol d D)) :
      (l.map (fun j => if good j.1.val then (0:K) * x j else 0)).sum = 0 := by
    induction l with
    | nil => rfl
    | cons j l ih => rw [List.map_cons,List.sum_cons,ih]; simp [Semiring.zero_mul,AddCommMonoid.add_zero]
  rw [decode,h]
  simp [forward,value,Adder.eval]
  grind

end ThinMatmul.SignedPacket
