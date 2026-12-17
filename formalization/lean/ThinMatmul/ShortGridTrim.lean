import ThinMatmul.ShortGridFilter

/-! Drop a subset of first forms which vanish after the inputs
have been restricted, along with all terms using those forms. -/
namespace ThinMatmul.ShortGrid
open Lean.Grind Transpose ScanCircuit MultiTensor GroupedRect FiniteFormula
universe w
variable {K : Type w} [CommRing K] {A Q T : Type} {a b k u v : Nat}

structure Projection (A T : Type) where
  keys : Schedule T
  distinct : keys.entries.Nodup
  index : A → Option T
  old : T → A
  back : ∀ i j, index i = some j → old j = i

namespace Projection
variable (p : Projection A T) (F : Recipe K a b k A Q)

def keep (q : Q) := (p.index (F.key q)).isSome

def trim : Recipe K a b k T (Live (p.keep F)) where
  pool := p.keys
  distinct := p.distinct
  wires := retained (p.keep F) F.wires
  key q := (p.index (F.key q.val)).get q.property
  first z := F.first (p.old z)
  right q := F.right q.val
  decode o q := F.decode o q.val

omit [CommRing K] in
theorem terms : (p.trim F).wires.size ≤ F.wires.size := count _ _

omit [CommRing K] in
theorem read (q : Live (p.keep F)) : p.old ((p.trim F).key q) = F.key q.val :=
  p.back _ _ (Option.some_get q.property).symm

theorem correct (ok : F.Correct) (zero : ∀ z, p.index z = none → ∀ i, F.first z i = 0) :
    (p.trim F).Correct := by
  intro X Y o
  refine Eq.trans ?_ (ok X Y o)
  apply restrict_sum
  · intro q
    have eq : (p.trim F).first ((p.trim F).key q) = F.first (F.key q.val) :=
      congrArg F.first (p.read F q)
    unfold ScanCircuit.dot
    simp only [eq]
    rfl
  · intro q h
    have e : p.index (F.key q) = none := by simpa [keep] using h
    simp only [ScanCircuit.dot,zero _ e,Semiring.zero_mul,sumOn_zero,Semiring.mul_zero]

variable (G : F.Networks u v)

def networks : (p.trim F).Networks u v where
  first := Bank.ports G.first ((grid u v).pair p.keys)
    (Dense.distinct_pair _ _ grid_nd p.distinct) (fun i => (i.1,p.old i.2))
  right := Bank.ports G.right (retained (p.keep F) G.right.outputs)
    (nodup _ _ G.right.outDistinct) Subtype.val
  decode := decoder (p.keep F) G.decode
  first_ok X i z := G.first_ok X i (p.old z)
  right_ok X q := G.right_ok X q.val
  decode_ok := by
    intro X o
    rw [decoder_eval,G.decode_ok]
    symm
    apply restrict_sum
    · intro q
      simp [pad,q.property,trim]
    · intro q h
      simp [pad,h,Semiring.mul_zero]

theorem cost :
    (p.networks F G).first.cost = G.first.cost ∧
    (p.networks F G).right.cost = G.right.cost ∧
    (p.networks F G).decode.cost ≤ G.decode.cost :=
  ⟨rfl,rfl,decoder_cost _ _⟩

end Projection
end ThinMatmul.ShortGrid
