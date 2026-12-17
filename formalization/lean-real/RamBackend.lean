import RamNamedBill
/-! The small-shape routine returns a named circuit. It need succeed
only on the one shape queried by the current execution. The evaluator
below performs no verification search. A complete extension at one
query is used only as a proof of agreement with earlier bounds. -/
namespace ThinMatmul.WordRAM
open PackedRam (lanes lanes_pos blocks)
variable {a b c d e f t h C D G W k r p s : ℕ}
variable {U : Type} [AddCommGroup U] {l : List (Digit U)}

abbrev Backend := (a b c bound : ℕ) → Option (Named a b c)

structure Request where
  a : ℕ
  b : ℕ
  c : ℕ
  limit : ℕ

def request (d e f g t D : ℕ) : Request :=
  let a := root d t
  let b := root e t
  let c := root (blocks f g) t
  ⟨a,b,c,D*(a*c)⟩

def Request.transposed (q : Request) := Request.mk q.a q.c q.b q.limit

namespace Backend

def issue (B : Backend) : Designer := fun a b c n =>
  match B a b c n with
  | none => none
  | some u => Tape.read u.tape

def Meets (B : Backend) (q : Request) :=
  ∃ u, B q.a q.b q.c q.limit = some u ∧ u.P.Correct ∧ u.emit.width q.a q.b q.c ≤ q.limit

def Charge (B : Backend) (q : Request) (cap fee : ℕ) :=
  ∃ u, B q.a q.b q.c q.limit = some u ∧ Tape.read u.tape = some (machine u.P) ∧
    (∀ build query : ℕ, build ≤ cap → query ≤ cap → u.charge build query ≤ fee) ∧
    u.tape.length ≤ fee ∧ ∀ z ∈ u.tape, z ≤ fee

variable {B : Backend} {q : Request}

private theorem witness (ok : Meets B q) :
    ∃ ref : Designer, Complete ref ∧ ref q.a q.b q.c q.limit = issue B q.a q.b q.c q.limit := by
  obtain ⟨u,hit,good,fit⟩ := ok
  let partialProgram : Designer := fun a b c n =>
    if a = q.a ∧ b = q.b ∧ c = q.c ∧ n = q.limit then some u.emit else none
  have sound : Sound partialProgram := by
    intro a b c n F done
    unfold partialProgram at done
    split at done
    · next equal =>
      obtain ⟨rfl,rfl,rfl,rfl⟩ := equal
      rw [← Option.some.inj done]
      rw [Named.width] at fit
      exact ⟨u.P,u.emitted,good,(max_le_iff.mp fit).1⟩
    · contradiction
  refine ⟨_,sound_complete sound,?_⟩
  have found : partialProgram q.a q.b q.c q.limit = some u.emit := by simp [partialProgram]
  rw [sound_success found,issue,hit]
  exact Tape.exact_read u.emit |>.symm

def volume (q : Request) := q.a*q.c

theorem query (ht : k+4 ≤ t) (ok : Meets B q)
    (bound : q.limit ≤ D*s) (big : Named.price D G ≤ s) (pos : 0 < s) :
    Charge B q (G*s^k) (s^t) := by
  obtain ⟨u,hit,_,fit⟩ := ok
  have bound' := fit.trans bound
  have units : 5+6*D ≤ s := by
    have base : 0 < 32*(D+1)^2 := by positivity
    have := (Nat.le_mul_of_pos_left (G+2048*(D+1)) base).trans
      ((Nat.le_add_left ..).trans big)
    omega
  have enough : 5+6*(D*s) ≤ s^t := by
    have x := Nat.mul_le_mul_right s units
    rw [add_mul,mul_assoc] at x
    apply (show 5+6*(D*s) ≤ s*s by omega).trans
    rw [← sq]
    exact Nat.pow_le_pow_right pos (by omega)
  refine ⟨u,hit,u.loaded,?_,?_,?_⟩
  · intro build query gen observe
    exact u.amortize bound' pos gen observe big ht
  · have len : u.tape.length ≤ 5+6*(D*s) := Tape.words _ u.fits (fit.trans bound)
    omega
  · intro z hz
    have h := Tape.word_bound _ u.fits (fit.trans bound) z hz
    omega

theorem agreement (valid : Valid l)
    (ok : Meets B (request d e f (lanes h (lengthBits 0 l)) t D)) :
    ∃ ref : Designer, Complete ref ∧
      build ref valid W h C D t d e f = build (issue B) valid W h C D t d e f := by
  obtain ⟨ref,all,done⟩ := witness ok
  refine ⟨ref,all,?_⟩
  dsimp only [request] at done
  simp only [build,template,done]

theorem turned (valid : Valid l)
    (ok : Meets B (request d e d (lanes h (lengthBits 0 l)) t D).transposed) :
    ∃ ref : Designer, Complete ref ∧
      build (Last.permute ref) valid W h C D t d e d =
      build (Last.permute (issue B)) valid W h C D t d e d := by
  obtain ⟨ref,all,done⟩ := witness ok
  refine ⟨ref,all,?_⟩
  dsimp only [request,Request.transposed] at done
  simp only [build,template,Last.permute,done]

end Backend

theorem built_at {src : Designer} {valid : Valid l} {u : Kit C}
    (hit : build src valid W h C D t d e f = some u) :
    u.a = root d t ∧ u.b = root e t ∧ u.c = root (blocks f (lanes h (lengthBits 0 l))) t := by
  simp only [build,bind,Option.bind,pure] at hit
  split at hit
  · contradiction
  · dsimp only at hit
    split at hit
    · contradiction
    · cases hit
      exact ⟨rfl,rfl,rfl⟩

end ThinMatmul.WordRAM
