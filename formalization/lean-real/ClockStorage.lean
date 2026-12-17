import ClockLive

/-! Materialize every split position, inverse, passive shape,
rank continuation and terminal order in finite arrays. The charge
counts allocated slots and one header per plan node. It does not
charge for computing the source of an entry. -/
set_option maxHeartbeats 600000
set_option maxRecDepth 4200
namespace ThinMatmul.LiveCap.Computed
open MultiState PackedBranch PackedHistory ClockPlan
open RunClock (State Counts)
open ThinMatmul.Dyadic (Pair)
variable {I J : Type} {s n : ℕ} {F G : Shapes s} {j : Job} {jobs : List Job}

namespace Storage

def finite {X : Type} (x : Fin s → X) :
    {f : Fin s → X // f = x} :=
  let v := Vector.ofFn x
  ⟨fun i => v[i.val], funext fun i => by simp [v]⟩

/-- Store a dependent family without any runtime type test. -/
def family {X : Fin s → Type} (x : ∀ i, X i) :
    {f : ∀ i, X i // f = x} :=
  let v : Vector (Sigma X) s := Vector.ofFn (fun i => ⟨i,x i⟩)
  have h (i : Fin s) : v[i.val] = ⟨i,x i⟩ := by simp [v]
  ⟨fun i => cast (congrArg X (congrArg Sigma.fst (h i))) (v[i.val]).snd, by
    funext i
    exact (show ∀ (p : Sigma X) (e : p = ⟨i,x i⟩),
        (cast (congrArg X (congrArg Sigma.fst e)) p.snd : X i) = x i from by
      rintro p rfl
      rfl) _ (h i)⟩

variable {l t : ℕ}

def split (π : Split s l t) : {ρ : Split s l t // ρ = π} :=
  let u := finite (fun i => π.pos (.inl i))
  let v := finite (fun i => π.pos (.inr i))
  let r := finite π.read
  let p := Sum.elim u.val v.val
  have e : p = π.pos := by
    funext i
    cases i <;> simp only [p,u.property,v.property,Sum.elim_inl,Sum.elim_inr]
  let a : Split s l t := ⟨p,r.val,by rw [e,r.property];exact π.at_pos,
    by rw [e,r.property]; exact π.at_read⟩
  ⟨a,by
    have h : ∀ (b : Split s l t), b.pos = π.pos → b.read = π.read → b = π := by
      cases π
      rintro ⟨_,_,_,_⟩ rfl rfl; rfl
    exact h a e r.property⟩

theorem width (π : Split s l t) : l + t = s := by
  let e : Fin l ⊕ Fin t ≃ Fin s := ⟨π.pos,π.read,π.at_pos,π.at_read⟩
  simpa using Fintype.card_congr e

def frame (a : Layout s j) : {b : Layout s j // b = a} :=
  let p := split a.split
  let r := finite a.rest
  ⟨⟨a.t,p.val,r.val⟩,by rw [p.property,r.property]⟩

end Storage
end ThinMatmul.LiveCap.Computed
