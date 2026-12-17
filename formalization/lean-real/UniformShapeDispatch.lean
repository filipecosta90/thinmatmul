import UniformShapeImage
/-! The selected tape and the physical image are obtained by a single
deterministic option-valued procedure. -/
set_option autoImplicit false
set_option maxHeartbeats 1000000
set_option maxRecDepth 5300
set_option cleanup.letToHave false
namespace ThinMatmul.Aspect.Mesh.Transition
open WordRAM Straight Real
open PackedRam (matrix blocks rowOrder times)
variable {a b c C h W k t d e f H : ℕ} {P : ParserCharge} {T : Tariff} {z : ℝ}
variable {U : Type} [AddCommGroup U] {l : List (Digit U)}

theorem Proof.started (p : Proof P T C h W d e f z) (valid : Valid l)
    (hs : 0<lengthBits 0 l) (fit : lengthBits 0 l ≤ C*h) :
    let t := power P T+3
    let a := root d t
    let b := root e t
    let c := root f t
    let Q := Mesh.build a b c
    ∃ v : Image (2*C), launch valid W h C d e f t = some ⟨a,b,c,Q.emit,v⟩ ∧
      v.chip.Small h ∧
      ((ticket P T Q + Q.emit.elapsed v.chip h 1 l.length a b c t:ℕ):ℝ) ≤ rate C (power P T)*z ∧
      ∀ (D : Instance l) (X : Grid d e → U) (Y : Grid e f → U),
        Q.emit.amplify v.chip W h 1 l.length (lengthBits 0 l) a b c t d e f
          D.input (binary l 1 X) (binary l 1 Y) = binary l 1 (matrix (bi D.op) X Y) := by
  intro t a b c Q
  obtain ⟨v,hit,small,ok⟩ := launch_ok valid p.hh hs fit p.room d e f t
  have ht : 0<t := by unfold t;omega
  have ha : 0<a := root_positive p.left ht
  have hb : 0<b := root_positive p.mid ht
  have hc : 0<c := root_positive p.right ht
  have row : d ≤ a^t := (root_ok p.left ht).1
  have mid : e ≤ b^t := (root_ok p.mid ht).1
  have col : f ≤ c^t := (root_ok p.right ht).1
  refine ⟨v,hit,small,on_chip ha hb hc p.hh p.budget hs fit row col Q p.work small,?_⟩
  intro D X Y
  rw [Q.emitted]
  exact amplify_correct D ok hs (by decide) p.right ha hc Q.P Q.valid t row mid
    (by simpa [blocks] using col) X Y

def Installed (P : ParserCharge) (T : Tariff) (h W d e f : ℕ)
    (s : Kit C) (digits extra : ℕ) (z : ℝ) :=
  let t := power P T+3
  let Q := Mesh.build s.a s.b s.c
  s.a = root d t ∧ s.b = root e t ∧ s.c = root f t ∧
  Tape.read Q.tape = some s.body ∧ Q.tape.length < W ∧
  (∀ j ∈ Q.tape, j < W) ∧ s.hardware.chip.Small h ∧
  (∀ j ∈ [d,e,f], (seek j t j 0).peak < W) ∧
  let L := rootTime d e f t + (ticket P T Q +
    s.body.elapsed s.hardware.chip h 1 digits s.a s.b s.c t + extra)
  L + 1024*(d*f) < W ∧ (L:ℝ) ≤ fullRate C (power P T)*z

theorem Proof.stamp (p : Proof P T C h W d e f z) (v : Image (2*C)) (small : v.chip.Small h)
    (digits extra : ℕ)
    (limit : ((envelope C (power P T):ℝ)+1024)*z < W) :
    let t := power P T+3
    let a := root d t
    let b := root e t
    let c := root f t
    let Q := Mesh.build a b c
    ((ticket P T Q + Q.emit.elapsed v.chip h 1 digits a b c t + extra:ℕ):ℝ)
        ≤ intRate C (power P T)*z →
    Installed P T h W d e f (⟨a,b,c,Q.emit,v⟩ : Kit C) digits extra z := by
  intro t a b c Q le
  have ht : 0<t := by unfold t;omega
  have ha : 0<a := root_positive p.left ht
  have hb : 0<b := root_positive p.mid ht
  have hc : 0<c := root_positive p.right ht
  have ok : Q.P.Correct := Q.valid
  have pos : 0 < Q.P.work := (Nat.mul_pos ha hc).trans_le
    ((le_max_right _ _).trans ((all_areas ok ha hb hc).trans (by unfold Bilinear.work;omega)))
  have w : (Q.P.work:ℝ) ≤ z :=
    (show (Q.P.work:ℝ) ≤ (Q.P.work:ℝ)^t by
      exact_mod_cast Nat.le_self_pow ht.ne' Q.P.work).trans p.work
  have cost := p.cover.total _ le
  have len : 11*Q.P.work < W := by
    have den : 0≤z := (Nat.cast_nonneg _).trans p.size
    have lower : 0 ≤ (envelope C (power P T):ℝ) * z := mul_nonneg (Nat.cast_nonneg _) den
    have : (11:ℝ)*Q.P.work < W := by linarith
    exact_mod_cast this
  obtain ⟨n,u⟩ := Field.tape Q.toNamed ha hb hc ok le_rfl pos
  exact ⟨rfl,rfl,rfl,Q.loaded.trans (congrArg some Q.emitted.symm),n.trans_lt len,
    fun j hj => (u j hj).trans_lt (by change 3*Q.P.work < W;omega),small,p.cover.peak,cost⟩

end ThinMatmul.Aspect.Mesh.Transition
