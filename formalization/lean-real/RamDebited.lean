import RamScriptLast

/-! Insert a concrete charge for the root computation and for each
request made by the numbering algorithm. The bill is evaluated at
the dimensions of the kit actually returned by build. -/
namespace ThinMatmul.WordRAM
open PackedRam (lanes)
variable {U : Type} [AddCommGroup U] {l : List (Digit U)} {valid : Valid l}
variable {W h C D G k t d e f extra L : ℕ} {gen : Backend}

abbrev Tariff := ℕ → ℕ → ℕ

def Tariff.Fits (cost : Tariff) (G k : ℕ) : Prop :=
  ∀ a c, cost a c ≤ G*(a*c)^k

namespace Backend
variable {cost : Tariff}

def Spent (B : Backend) (q : Request) (body : Program) (W fee time L : ℕ) : Prop :=
  ∃ u, B q.a q.b q.c q.limit = some u ∧ u.P.Correct ∧
    Tape.read u.tape = some body ∧ u.tape.length < W ∧
    (∀ z ∈ u.tape, z < W) ∧ u.charge fee fee + time ≤ L

theorem Invoice.debit {q : Request} {body : Program} {cap fee time : ℕ}
    (p : gen.Invoice q body W cap time L) (le : fee ≤ cap) :
    gen.Spent q body W fee time L := by
  obtain ⟨u,h,c,r,s,b,k⟩ := p
  exact ⟨u,h,c,r,s,b,k _ _ le le⟩

def Paid (gen : Backend) (valid : Valid l) (W h C D t d e f : ℕ) (cost : Tariff)
    (extra L : ℕ) : Prop :=
  ∃ u, build gen.issue valid W h C D t d e f = some u ∧
    gen.Spent (request d e f (lanes h (lengthBits 0 l)) t D)
      u.body W (cost u.a u.c) (u.time h t l.length (lengthBits 0 l) d e f + extra) L

def LastPaid (gen : Backend) (valid : Valid l) (W h C D t d e : ℕ) (cost : Tariff)
    (extra L : ℕ) : Prop :=
  ∃ u, build (Last.permute gen.issue) valid W h C D t d e d = some u ∧
    gen.Spent (request d e d (lanes h (lengthBits 0 l)) t D).transposed
      u.body W (cost u.a u.c) (Last.elapsed u h t l.length (lengthBits 0 l) d e + extra) L

theorem Installed.debit (run : gen.Installed valid W h C D t d e f G k extra L)
    (le : cost.Fits G k) :
    gen.Paid valid W h C D t d e f cost extra L := by
  obtain ⟨u,r,p⟩ := run
  exact ⟨u,r,p.debit (le _ _)⟩

theorem LastInstalled.debit (run : gen.LastInstalled valid W h C D t d e G k extra L)
    (le : cost.Fits G k) :
    gen.LastPaid valid W h C D t d e cost extra L := by
  obtain ⟨u,r,p⟩ := run
  exact ⟨u,r,p.debit (le _ _)⟩

end Backend
end ThinMatmul.WordRAM
