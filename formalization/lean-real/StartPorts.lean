import StartIndex

/-! Implement the two partial coordinate maps at each end of the
initial transform. A failed lookup leaves the port unconnected. -/
set_option autoImplicit false
set_option maxHeartbeats 800000
set_option maxRecDepth 6200
set_option cleanup.letToHave false
namespace ThinMatmul.IntegralAlgebra.Initial.Replay
open Population (ell)
open SmoothOrders (needed lengthAt Reserved reservation)
open SingleRun.Spare (reserved)
open SpareCopies Layer IntegralLayers WindowPower GradedMoments
attribute [local instance] Lean.Grind.Semiring.natCast
variable {m n d t p H P : ℕ} {gs : SingleRun.Lists} {W : needed n gs → ℕ}
  (R : Reserved n H (lengthAt n gs) p m W)

open PackedFourier.X (bundle)
universe u
variable {F : Type u} [Lean.Grind.CommRing F]

open PackedFourier.X (stripe)
variable (fit : t*(n+1) ≤ d*ell n^2)

def source (fit : t*(n+1) ≤ d*ell n^2) (z : Local R d t) : Option (Address n d t) :=
  letI := addressEq (radius n) (SpareCopies.digits (rows R t))
  (unpad (radius n) (rows R t) z.2).bind fun u =>
    let a := SpareCopies.unpack (radius n) (rows R t) u
    locate (addressCode n d t) (encode R fit)
      (z.1,a.1,fun i => (Fourier.J (inverse (roots R) a.2 i)).val)

theorem source_eq (z : Local R d t) : source R fit z = src R fit z := by
  let inst := addressEq (radius n) (SpareCopies.digits (rows R t))
  have ok : Fourier.compatible (roots R) := (digits_spec R.1 (pos_order R) (fit_order R).2.2).1
  simp only [source,src,locate_eq _ _ (encode_inj R fit),PackedFourier.X.key]
  apply congrArg (Option.bind _)
  funext i
  erw [inverse_eq _ ok]
  rfl

def target (fit : t*(n+1) ≤ d*ell n^2) (b : Address n d t) : Option (Local R d t) :=
  let c := stripe (Nat.two_pow_pos _) (room R fit) b.1
  let val := Fin.val ∘ b.2
  if hj : ∀ i, val i < (rootTransform R).n then
    let z := encodeIndex (roots R) t (fun i => ⟨val i,order R ▸ hj i⟩)
    some (c.1,position (radius n+1) _ (widen (radius n) _ c.2) z)
  else none

theorem target_eq (b : Address n d t) : target R fit b = dst R fit b := by
  unfold target dst PackedFourier.X.layout
  dsimp only
  split
  · rw [encodeIndex_eq];rfl
  · rfl

variable (e : Address n d (2*d) ≃ Slice n d t)

def entry (fit : t*(n+1) ≤ d*ell n^2) (e : Address n d (2*d) ≃ Slice n d t)
    (u : Frame R d t) : Option (Place n d) :=
  (source R fit u.2).map fun i => (visible n d).put (e.symm (u.1,i))

def exit (fit : t*(n+1) ≤ d*ell n^2) (e : Address n d (2*d) ≃ Slice n d t)
    (i : Place n d) : Option (Frame R d t) :=
  ((visible n d).get i).bind fun a => (target R fit (e a).2).map (Prod.mk (e a).1)

theorem entry_eq : entry R fit e = input R fit e := by
  funext i;simp only [entry,input,source_eq]

theorem exit_eq : exit R fit e = output R fit e := by
  funext i;simp only [exit,output,target_eq]

end ThinMatmul.IntegralAlgebra.Initial.Replay
