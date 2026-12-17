import InputLast
import RamCharged

/-! For a fixed exponent below one half, use the same generated source,
field presentation and word size for the paid upper bound and the
adaptive probe lower bound. -/
set_option autoImplicit false
set_option maxHeartbeats 500000
set_option maxRecDepth 4000
namespace ThinMatmul.WordRAM.Input
open PackedRam (width width_bounds blocks blocks_bounds)
open Straight (Grid)
open _root_.ThinMatmul.WordRAM.Monic (V digits op)
variable {p r n m g W i j k : ℕ}

open Filter Real
open PackedRam (lanes)
noncomputable section
variable {X β : ℝ}

theorem volume_eq (hp : 2≤p) (r : ℕ) : volume (digits hp r) = p^r := by
  have pm : ∀ i ∈ digits hp r, i.m = p := by
    simp [Monic.digits,layout,Monic.data,atLane]
  have q := List.map_congr_left (f:=Digit.m) (g:=fun _ => p) pm
  rw [volume,q,List.map_const',Monic.digits_len,List.prod_replicate]

/-- The lower bound is on a single input, for any deterministic
implementation producing the same packed polynomial product. -/
def Matched (src : Supplier) (D t C w : ℕ) (K : ℝ)
    (_hn : 2≤n) (hm : 0<m) (hp : 2≤p) (hr : 0<r) :=
  let h := measured n n
  let gen := src.last.backend
  let g := lanes h (r*width p)
  (∃ L, Space n (windowRatio 1) C h n n L w ∧
    (L:ℝ) ≤ K*target n r p ∧
    Last.UsingPolynomial gen.issue hp r (2^(w*h)) h C D t n m 1 L ∧
    gen.LastPaid (Monic.digits_valid hp r) (2^(w*h)) h C D t n m src.data.bill
      (Monic.prepare r) L) ∧
  (0<w*h ∧ target n r p/scale w ≤ (blocks (length n r p) (w*h):ℝ) ∧
    (blocks (length n r p) (w*h):ℝ) ≤ (2*scale w+1)*target n r p) ∧
  ∀ Q T, Executes hp r n m (w*h) gen.issue (2^(w*h)) h C D t Q T →
    (∀ i < blocks (length n r p) (w*h), i ∈ path hp hr hm n g T) ∧
    target n r p / scale w ≤ ((path hp hr hm n g T).length:ℝ)

theorem optimal (lo : 0≤β) (hi : β<1/2) :
    ∃ (src : Supplier) (D t : ℕ), 0<t ∧ src.Registered ∧
    ∀ X : ℝ, 0≤X → ∃ (C w : ℕ) (K : ℝ), 0<K ∧ 0<scale w ∧
    ∀ᶠ n : ℕ in atTop, ∃ hn : 2≤n, ∀ m : ℕ, ∀ hm : 0<m, (m:ℝ)≤(n:ℝ)^β →
      ∀ (p r : ℕ) (hp : 2≤p) (hr : 0<r), ((p^r:ℕ):ℝ) ≤ (n:ℝ)^X →
        Matched src D t C w K hn hm hp hr := by
  obtain ⟨src,D,t,pos,reg,both⟩ := both_charged lo hi
  refine ⟨src,D,t,pos,reg,?_⟩
  intro X hx
  obtain ⟨C,w,K,ok⟩ := (both X hx).2
  refine ⟨C,w,|K|+1,by positivity,scale_pos _,?_⟩
  filter_upwards [ok,eventually_ge_atTop 2] with n run hn
  refine ⟨hn,?_⟩
  intro m hm size p r hp hr fit
  obtain ⟨L,space,cost,field,paid⟩ := (run m hm size).1 p r hp hr fit
  have digitsPos : 0 < lengthBits 0 (digits hp r) := by
    rw [Monic.digits_bits]; exact Nat.mul_pos hr (Nat.succ_pos _)
  obtain ⟨R,room,_,made,_⟩ := (run m hm size).2 _ _ (Monic.digits_valid hp r)
    digitsPos (by rw [volume_eq]; exact fit)
  have sz := measure hn hp hr space
  have pp : 0≤target n r p := by
    have pg := logb_nonneg (by norm_num : (1:ℝ)<2)
      (show (1:ℝ)≤((p^r:ℕ):ℝ) by exact_mod_cast (show 1≤p^r from Nat.pow_pos (by omega)))
    have ng := logb_nonneg (by norm_num : (1:ℝ)<2)
      (show (1:ℝ)≤n by exact_mod_cast (show 1≤n by omega))
    unfold target
    positivity
  have fee : (L:ℝ) ≤ (|K|+1)*target n r p := by
    rw [←pow_two] at cost
    exact cost.trans (mul_le_mul_of_nonneg_right
      ((le_abs_self _).trans (by linarith : |K|≤|K|+1)) pp)
  refine ⟨⟨L,space,fee,field,paid⟩,sz,?_⟩
  intro Q T code
  exact ⟨(last_words made hr hm sz.1 code).1,last_lower hn hr hm room made code⟩

end

end ThinMatmul.WordRAM.Input
