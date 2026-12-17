import RamBackend

/-! Substitute a concrete compilation charge into a clock bound.
The amount billed includes the external template construction, wire
renumbering, output queries, and writing and reading the tape. -/
namespace ThinMatmul.WordRAM
open PackedRam (lanes lanes_pos blocks)
variable {d e f t h C D G W k L : ℕ}
variable {U : Type} [AddCommGroup U] {l : List (Digit U)}

def required (d f g t : ℕ) := root d t * root (blocks f g) t

def Request.run (q : Request) (s : Designer) := s q.a q.b q.c q.limit

theorem selected {src : Designer} {valid : Valid l} {u : Kit C}
    (hit : build src valid W h C D t d e f = some u) :
    (request d e f (lanes h (lengthBits 0 l)) t D).run src = some u.body := by
  simp only [build,bind,Option.bind,pure] at hit
  split at hit
  · contradiction
  · next a _ e =>
    dsimp only at hit
    split at hit
    · contradiction
    · cases hit
      exact e

namespace Backend
variable {B : Backend} {q : Request} {s : ℕ}

/-- A single tape from the requested named backend provides the body
actually run, with every cell and index fitting in one machine word.
Production and access costs are measured in bit operations. -/
def Invoice (B : Backend) (q : Request) (body : Program) (W cap time L : ℕ) : Prop :=
  ∃ u, B q.a q.b q.c q.limit = some u ∧ u.P.Correct ∧
    Tape.read u.tape = some body ∧ u.tape.length < W ∧
    (∀ z ∈ u.tape, z < W) ∧
    ∀ produce query : ℕ, produce ≤ cap → query ≤ cap →
      u.charge produce query + time ≤ L

theorem invoice {body : Program} {time : ℕ}
    (ht : k+4 ≤ t) (ok : Meets B q)
    (bound : q.limit ≤ D*s) (big : Named.price D G ≤ s) (pos : 0 < s)
    (hit : q.run (issue B) = some body) (safe : L < W)
    (deadline : ∀ z ≤ 1*s^t, z + time ≤ L) :
    Invoice B q body W (G*s^k) time L := by
  obtain ⟨u,done,_,charge,size,elems⟩ := query ht ok bound big pos
  obtain ⟨v,yes,good,_⟩ := ok
  rw [done] at yes
  have eq := Option.some.inj yes
  subst v
  have room : s^t < W := by
    have := deadline (s^t) (by simp)
    omega
  rw [Request.run,issue,done] at hit
  refine ⟨u,done,good,hit,size.trans_lt room,fun z hz => (elems z hz).trans_lt room,?_⟩
  intro prod query gen obs
  exact deadline _ (by rw [one_mul];exact charge prod query gen obs)

theorem ledger {src : Designer} {valid : Valid l} {u : Kit C} {time : ℕ}
    (ht : k+4 ≤ t) (hd : 0 < d) (hf : 0 < f)
    (hit : build src valid W h C D t d e f = some u) (ok : Meets B q)
    (issued : q.run (issue B) = (request d e f (lanes h (lengthBits 0 l)) t D).run src)
    (limit : q.limit = D*required d f (lanes h (lengthBits 0 l)) t)
    (big : Named.price D G ≤ root d t) (safe : L < W)
    (deadline : ∀ z ≤ 1*(u.a*u.c)^t, z + time ≤ L) :
    Invoice B q u.body W (G*(u.a*u.c)^k) time L := by
  obtain ⟨ha,_,hc⟩ := built_at hit
  have ht' : 0 < t := by omega
  have ar : 0 < u.a := by
    have h := (root_ok hd ht').1
    rw [← ha] at h
    by_contra! fail
    rw [Nat.eq_zero_of_le_zero fail,zero_pow ht'.ne'] at h
    omega
  have cr : 0 < u.c := by
    have hg := lanes_pos h (lengthBits 0 l)
    have hi := (PackedRam.blocks_bounds f hg).1
    have above : 0 < blocks f (lanes h (lengthBits 0 l)) :=
      Nat.pos_of_mul_pos_right (hf.trans_le hi)
    have h := (root_ok above ht').1
    rw [← hc] at h
    by_contra! fail
    rw [Nat.eq_zero_of_le_zero fail,zero_pow ht'.ne'] at h
    omega
  rw [← ha] at big
  exact invoice ht ok (D:=D) (by rw [limit,required,ha,hc])
    (big.trans (Nat.le_mul_of_pos_right _ cr)) (Nat.mul_pos ar cr)
    (issued.trans (selected hit)) safe deadline

end Backend
end ThinMatmul.WordRAM
