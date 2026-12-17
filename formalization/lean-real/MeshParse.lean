import MeshIssued
import MeshRecords
import MeshArgs

/-! Interpret a bounded list of integers. Reject incorrect dimensions,
infeasible loans and invalid permutations before invoking the circuit
compiler. The dimensions of a successful instruction are part of its type. -/
set_option autoImplicit false
set_option maxHeartbeats 1400000
set_option maxRecDepth 5300
set_option cleanup.letToHave false
namespace ThinMatmul.Aspect.Mesh
open Scale
open Splits.Mesh (Guard makeSize emit)
open ShortListScale (Φ)
open Population (r ell)
open SingleRun (loan)
open ThinMatmul.Shape (gain)
variable {a b c n d i j k M B : ℕ} {s : Size}
open Splits.Mesh (accept accept_iff)
attribute [local csimp] Engine.amount_eq Engine.stretch_eq

abbrev Recipe := Script 150001 (@Issued)

structure Item where
  a : ℕ
  b : ℕ
  c : ℕ
  plan : Recipe a b c

def lay (u : Item) (a b c i j k : ℕ) : Option Item :=
  if h : 0<u.a ∧ 0<u.c ∧ i≤a*u.a ∧ j≤b*u.b ∧ k≤c*u.c then
    some ⟨i,j,k,.tile u.plan h.1 h.2.1 h.2.2.1 h.2.2.2.1 h.2.2.2.2⟩
  else none

def twist (u : Item) (i j k : ℕ) : Option Item :=
  if h : [i,j,k].Perm [u.a,u.b,u.c] then some ⟨i,j,k,.orient u.plan h⟩ else none

def stack (M : ℕ) (u : Item) (a b c n d : ℕ) : Option Item :=
  if h : 0<u.a ∧ 0<u.b ∧ 0<u.c ∧ 2^(n*d) ≤ M ∧ a ≤ (n+2)^2 ∧ Splits.Mesh.accept a b c n d = true then
    let ok := accept_iff.mp h.2.2.2.2.2
    have hd : Φ n ≤ d := by rw [Φ,BlockVariance.sigma,← Nat.mul_assoc]; exact ok.many
    let v := emit a b c n d ok
    some ⟨_,_,_,.batch u.plan h.1 h.2.1 h.2.2.1 v (.ints ok h.2.2.2.2.1) ok.big hd⟩
  else none

def parse (M : ℕ) : List Token → Option Item
  | [] => none
  | t::l =>
    match t.tag with
    | 0 => some ⟨t.a,t.b,t.c,.direct t.a t.b t.c⟩
    | 1 => (parse M l).bind (fun u => lay u t.a t.b t.c t.i t.j t.k)
    | 2 => (parse M l).bind (fun u => stack M u t.a t.b t.c t.i t.j)
    | 3 => (parse M l).bind (fun u => twist u t.i t.j t.k)
    | _ => none

def read (M a b c : ℕ) (l : List Token) : Option (Recipe a b c) :=
  match parse M l with
  | none => none
  | some ⟨i,j,k,p⟩ =>
    if h : i=a ∧ j=b ∧ k=c then
      if p.length ≤ 11 ∧ ∀ j ∈ p.args, j ≤ M then
        some (h.1 ▸ h.2.1 ▸ h.2.2 ▸ p)
      else none
    else none

end ThinMatmul.Aspect.Mesh
