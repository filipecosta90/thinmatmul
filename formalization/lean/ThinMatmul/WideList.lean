import ThinMatmul.ScalingCost

/-!
Appendices H and I, wider list. No upper bound on q or x.
Let φ stand for Φ. The integer exponent used for the per-factor
slot and work budget is φ + ceil(M² d/n). The proof charges even
the cost of repeating that overhead at every factor.
-/
namespace ThinMatmul.WideList
open Lean.Grind ThinMatmul.ScanCost ThinMatmul.WeightedRows ThinMatmul.ScanCircuit
open ThinMatmul.Transpose (Network)
universe u
variable {K : Type u} {I J : Type} {n q t d φ M c x ν : Nat}

variable (N : Network K J I)

/-- Apply the network one digit at a time, charging a whole copy
per suffix. One table entry serves all first digits. -/
def run [CommRing K] [DecidableEq I] [DecidableEq J] :
    Nat → (List J → K) → List I → K
  | 0, X => fun _ => X []
  | d+1, X =>
    let parts := N.inputs.entries.map (fun j => (j,run d (fun l => X (j::l))))
    let table := (words N.outputs.entries d).map (fun w =>
      (w,N.eval (fun j => lookup j (fun _ => 0) parts w)))
    fun row => match row with
      | [] => 0
      | i::w => lookup w (fun _ => 0) table i

theorem run_correct [CommRing K] [DecidableEq I] [DecidableEq J]
    (d : Nat) (X : List J → K) (w : List I) (h : w.length = d) :
    run N d X w = tensor N.inputs.entries (matrix N) w X := by
  induction w generalizing d X with
  | nil => subst d; rfl
  | cons i w ih =>
    subst d
    have mem : w ∈ words N.outputs.entries w.length :=
      (mem_words _ _ _).mpr ⟨rfl, fun j _ => N.outputs.covers j⟩
    rw [List.length_cons,run]
    dsimp only
    rw [lookup_map _ _ _ mem, matrix_apply, tensor]
    apply congrArg (ScanCircuit.dot _ _ _)
    funext j
    rw [lookup_map _ _ _ (N.inputs.covers j),ih _ _ rfl]

def cost : Nat → Nat
  | 0 => 0
  | d+1 => N.inputs.size * cost d + (words N.outputs.entries d).length*N.cost

theorem cost_bound {s : Nat} (i : N.inputs.size ≤ s)
    (o : N.outputs.size ≤ s) (w : N.cost ≤ s) (t : Nat) :
    cost N t ≤ t*s^t := by
  induction t with
  | zero => simp [cost]
  | succ t ih =>
    rw [cost, words_length]
    apply Nat.le_trans (Nat.add_le_add (Nat.mul_le_mul i ih)
      (Nat.mul_le_mul (Nat.pow_le_pow_left o t) w))
    rw [Nat.pow_succ]; grind

theorem ceil_pos {p s : Nat} (hp : 0 < p) (hs : 0 < s) : 0 < cutoff p s := by
  have h : p ≤ cutoff p s * s := (cutoff_le_iff hs).mp (Nat.le_refl _)
  apply Nat.pos_of_ne_zero; intro h0
  rw [show cutoff p s = 0 by omega,Nat.zero_mul] at h
  omega

theorem ceil_upper {p s : Nat} (_hs : 0 < s) : cutoff p s * s ≤ p+s-1 :=
  Nat.div_mul_le_self _ _

/-- These conditions on φ hold for all sufficiently large n. -/
structure Parameters (n φ q t d : Nat) : Prop where
  pos : 2 ≤ n
  large : n ≤ φ
  small : 2*φ ≤ n^4
  many : φ ≤ q
  power : t = cutoff q (n^5)
  length : d = cutoff q t

namespace Parameters
variable (P : Parameters n φ q t d)
include P

theorem positive : 0 < n ∧ 0 < t ∧ 0 < d := by
  have hn : 0 < n := Nat.lt_of_lt_of_le (by decide) P.pos
  have hq := Nat.lt_of_lt_of_le hn (Nat.le_trans P.large P.many)
  have ht : 0 < t := P.power.symm ▸ ceil_pos hq (Nat.pow_pos hn)
  exact ⟨hn,ht,by rw [P.length]; exact ceil_pos hq ht⟩

theorem shapes :
    φ ≤ d ∧ d ≤ n^5 ∧ q ≤ d*t ∧ d*t < q+t ∧ t*n ≤ 2*q ∧
    (1 < t → n^5 ≤ 2*d) := by
  obtain ⟨hn,ht,_⟩ := P.positive
  have hp : 0 < n^5 := Nat.pow_pos hn
  have h1 : q ≤ t*n^5 := by rw [P.power]; exact (cutoff_le_iff hp).mp (Nat.le_refl _)
  have h2 : t*n^5 ≤ q+n^5-1 := by rw [P.power]; exact ceil_upper hp
  have h3 : q ≤ d*t := by rw [P.length]; exact (cutoff_le_iff ht).mp (Nat.le_refl _)
  have h4 : d*t ≤ q+t-1 := by rw [P.length]; exact ceil_upper ht
  have h5 : d ≤ n^5 := by rw [P.length,cutoff_le_iff ht,Nat.mul_comm]; exact h1
  have half (many : 1 < t) : n^5 ≤ 2*d := by
    apply Nat.le_of_mul_le_mul_right _ ht
    have := Nat.mul_le_mul_right (n^5) many
    grind
  have size : φ ≤ d := by
    by_cases large : 1 < t
    · have h := Nat.le_trans P.small (Nat.pow_le_pow_right hn (by decide : 4 ≤ 5))
      have := half large
      omega
    · rw [show t = 1 by omega,Nat.mul_one] at h3
      exact Nat.le_trans P.many h3
  have tn : t*n ≤ 2*q := by
    have e := Nat.mul_le_mul_left t (Nat.le_trans P.large size)
    have g := Nat.mul_le_mul_left t P.pos
    rw [Nat.mul_comm t d] at e
    omega
  exact ⟨size,h5,h3,by omega,tn,half⟩

theorem phi_cost : t*φ ≤ φ + cutoff q n := by
  have hn := P.positive.1
  have top : (t-1)*n^5 ≤ q := by rw [P.power]; exact Scaling.loss (Nat.pow_pos hn) _
  have cap : φ*n ≤ n^5 := by
    rw [Nat.pow_succ]
    exact Nat.mul_le_mul_right _ (Nat.le_trans (by omega : φ ≤ 2*φ) P.small)
  have h := Nat.le_trans (Nat.mul_le_mul_left (t-1) cap) top
  have bound := (cutoff_le_iff hn).mp (Nat.le_refl (cutoff q n))
  rw [← Nat.mul_assoc] at h
  have fit := Nat.le_of_mul_le_mul_right (Nat.le_trans h bound) hn
  rw [Nat.sub_mul,Nat.one_mul] at fit
  omega


theorem accumulated (hM : 1 ≤ M) :
    t * (φ + cutoff (M*M*d) n) ≤ 5 * (φ + cutoff (M*M*q) n) := by
  have hn := P.positive.1
  obtain ⟨_,_,_,top,tn,_⟩ := P.shapes
  have mm : 1 ≤ M*M := Nat.mul_pos hM hM
  have qmm : q ≤ M*M*q := Nat.le_mul_of_pos_left _ mm
  have cq := (cutoff_le_iff hn).mpr (Nat.le_trans qmm
    ((cutoff_le_iff hn).mp (Nat.le_refl (cutoff (M*M*q) n))))
  have cost : t*cutoff (M*M*d) n ≤ 4*cutoff (M*M*q) n := by
    apply Nat.le_of_mul_le_mul_right _ hn
    have b := Nat.mul_le_mul_left t (ceil_upper (p := M*M*d) hn)
    have lim := (cutoff_le_iff hn).mp (Nat.le_refl (cutoff (M*M*q) n))
    have step : d*t ≤ 2*q := by
      have h := Nat.mul_le_mul_left t P.pos
      omega
    have size := Nat.mul_le_mul_left (M*M) step
    have tmp : cutoff (M*M*d) n * n ≤ M*M*d+n := Nat.le_trans
      (ceil_upper hn) (Nat.sub_le _ _)
    have := Nat.mul_le_mul_left t tmp
    grind
  rw [Nat.mul_add]
  have := P.phi_cost
  omega

/-- Size and arithmetic work of the wider list for every q ≥ φ.
The input hypotheses are the single-factor bounds from Appendix F. -/
theorem wider {m : Nat} (hM : 1 ≤ M)
    (rows : N.outputs.size ≤ m * 2^(c*(φ + cutoff (M*M*d) n)))
    (cols : N.inputs.size = m)
    (base : N.cost ≤ m * 2^(c*(φ + cutoff (M*M*d) n))) :
    let cap := m^t * 2^((c+1)*5*(φ + cutoff (M*M*q) n))
    (words N.outputs.entries t).length ≤ cap ∧ cost N t ≤ cap ∧
    2*M*q ≤ 2*M*d*t := by
  let T := φ + cutoff (M*M*d) n
  let R := φ + cutoff (M*M*q) n
  let S := m * 2^(c*T)
  have tn : 0 < T := Nat.lt_of_lt_of_le P.positive.1 (Nat.le_trans P.large (Nat.le_add_right _ _))
  have ti : t ≤ t*T := Nat.le_mul_of_pos_right _ tn
  have scale : t + c*T*t ≤ (c+1)*5*R := by
    have h : t*T ≤ 5*R := P.accumulated hM
    have := Nat.mul_le_mul_left c h
    grind
  have cap : t*S^t ≤ m^t * 2^((c+1)*5*R) := by
    unfold S
    rw [Nat.mul_pow, ← Nat.pow_mul,Nat.mul_left_comm]
    apply Nat.mul_le_mul_left
    exact Nat.le_trans (Nat.mul_le_mul_right _
      (Nat.le_of_lt Nat.lt_two_pow_self)) (by
        rw [← Nat.pow_add]
        exact Nat.pow_le_pow_right (by decide) scale)
  have ci : N.inputs.size ≤ S := by rw [cols]; exact Nat.le_mul_of_pos_right _ (Nat.pow_pos (by decide))
  have h := P.shapes.2.2.1
  rw [words_length]
  exact ⟨Nat.le_trans (Nat.pow_le_pow_left rows _)
    (Nat.le_trans (Nat.le_mul_of_pos_left _ P.positive.2.1) cap),
    Nat.le_trans (cost_bound N ci rows base t) cap,
    by rw [Nat.mul_assoc (2*M)]; exact Nat.mul_le_mul_left _ h⟩

end Parameters

/-- Appendix D. ν is the complete divisor, including D.
The upper cutoff on x from the earlier proof is unnecessary. -/
theorem top_level (hn : 2 ≤ n) (hφ : n ≤ φ) (low : 3*n*φ ≤ x)
    (lo : n ≤ ν) (hi : 2*ν ≤ 3*n) (scale : q = x/ν) (M : Nat) :
    φ ≤ q ∧ x ≤ 2*n*q ∧ n*q ≤ x ∧
    M*x ≤ 2*M*q*n ∧ cutoff (M*M*q) n ≤ cutoff (M*M*x) (n*n) := by
  have hp : 0 < ν := by omega
  have hn' : 0 < n := by omega
  have xq : ν*q ≤ x := by rw [scale]; exact Nat.mul_div_le _ _
  have next : x < ν*(q+1) := by
    rw [scale, Nat.mul_add,Nat.mul_one]
    have := Nat.div_add_mod x ν
    have := Nat.mod_lt x hp
    omega
  have hz : 2*φ ≤ q := by
    rw [scale, Nat.le_div_iff_mul_le hp]
    have := Nat.mul_le_mul_right φ hi
    grind
  have lower := Nat.le_trans (Nat.mul_le_mul_right q lo) xq
  have upper : x ≤ 2*n*q := by
    have h1 := Nat.mul_le_mul_right (q+1) hi
    have h2 := Nat.mul_le_mul_left n (show 3 ≤ q by omega)
    grind
  refine ⟨by omega,upper,lower,?_,?_⟩
  · have := Nat.mul_le_mul_left M upper
    grind
  · apply (cutoff_le_iff hn').mpr
    apply Nat.le_of_mul_le_mul_right _ hn'
    have lim := (cutoff_le_iff (Nat.mul_pos hn' hn')).mp
      (Nat.le_refl (cutoff (M*M*x) (n*n)))
    have := Nat.mul_le_mul_left (M*M) lower
    grind

end ThinMatmul.WideList
