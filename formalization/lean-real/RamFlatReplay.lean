import RamFlatStage

/-! An extracted script is first-order finite data. Replaying each
archive gives exactly the packaged circuit of Straight.Script.emit.
All dependent guards concern only integer dimensions. -/
namespace ThinMatmul.WordRAM.Flat
open Straight
set_option exponentiation.threshold 262144
variable {I x y k r e a b c d u v N M : ℕ}

inductive Archive : ℕ → ℕ → ℕ → ℕ → Type where
  | start (a b : ℕ) : Archive a b 1 0
  | step {a b c d N M I x y k r e u v : ℕ} (prev : Archive a b c d)
    (L : Frame I x y k r e u v)
    (hi : 0<I) (hx : 0<x) (hk : 0<k) (hu : 0<u) (hv : 0<v)
    (rows : N≤a*x*u) (inner : M≤b*y*v) : Archive N M (c*k) (d+1)

def extract {a b c d : ℕ} : Script a b c d → Archive a b c d
  | .vector _ _ => .start _ _
  | .stage prev F B _ _ _ _ hi hx hk hu hv rows inner _ _ _ =>
    .step (extract prev) (frame F B) hi hx hk hu hv rows inner

def applyFrame (p : Named a b c) (L : Frame I x y k r e u v)
    (hi : 0<I) (hx : 0<x) (hk : 0<k) (hu : 0<u) (hv : 0<v)
    (rows : N≤a*x*u) (inner : M≤b*y*v) : Named N M (c*k) :=
  letI := p.eq
  if hp : 0 < p.P.products then
    ⟨L.compile p.P hx hk hp hi hu hv rows inner,inferInstance⟩
  else (.direct N M (c*k) : Design N M (c*k)).run

def replay {a b c d : ℕ} : Archive a b c d → Named a b c
  | .start _ _ => ⟨Bilinear.directCode _ _ 1,inferInstance⟩
  | .step prev L hi hx hk hu hv rows inner =>
    applyFrame (replay prev) L hi hx hk hu hv rows inner

def named (p : Output a b c) : Named a b c := ⟨p.P,p.eq⟩

theorem same {u v : Named a b c} (e : u.P = v.P) : u=v := by
  cases u
  cases v
  simp only at e
  subst_vars
  congr 1
  exact Subsingleton.elim _ _

set_option maxHeartbeats 700000 in
theorem replay_exact (s : Script a b c d) :
    replay (extract s) = named s.emit := by
  induction s with
  | vector => rfl
  | stage prev F B ok f g z hi hx hk hu hv rows inner ha hb hc ih =>
    rw [extract,replay,ih]
    have hp := positive prev.emit.P prev.emit.ok ha hb hc
    apply same
    rw [applyFrame,dite_eq_left (show 0 < (named prev.emit).P.products from hp)]
    let _ : DecidableEq (named prev.emit).P.W := (named prev.emit).eq
    exact Frame.exact_code (named prev.emit).P hx hk hp hi hu hv rows inner F B

theorem archived (s : Script a b c d) :
    Tape.read (replay (extract s)).tape = some (machine s.emit.P) := by
  rw [replay_exact,Named.loaded]
  rfl

end ThinMatmul.WordRAM.Flat
