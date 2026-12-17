import IntegralInitial

/-! Coordinate wires for one reserved bundle, with every unused
suffix left in place. Both ends are partial functions, and every
missing source or destination denotes a zero wire. -/
namespace ThinMatmul.IntegralAlgebra.Initial
open SpareCopies
open SmoothOrders (needed lengthAt Reserved reservation)
open PackedFourier.X (load fetch stripe)
open Population (ell)
open SingleRun.Spare (reserved)
open IntegralLayers (raw)
noncomputable section
variable {m n d t p H : ℕ} {gs : SingleRun.Lists} {W : needed n gs → ℕ}

abbrev Address (n d t : ℕ) := Fin (reserved n d) × (Fin t → Fin (reservation n (2^n)))

section Wire
variable {A B : Type}

open Classical in
def lookup (e : A → B) (b : B) : Option A :=
  if h : ∃ a, e a = b then some h.choose else none

theorem lookup_delta {K : Type} [Lean.Grind.CommRing K] [DecidableEq A] [DecidableEq B]
    (e : A → B) (inj : Function.Injective e) (a : A) (b : B) :
    (lookup e b).elim (0:K) (MultiTensor.delta a) = MultiTensor.delta (e a) b := by
  unfold lookup
  split
  · rename_i h
    change MultiTensor.delta a h.choose = _
    have e' : e a = b ↔ a = h.choose :=
      ⟨fun f => inj (f.trans h.choose_spec.symm),fun f => (congrArg e f).trans h.choose_spec⟩
    simp only [MultiTensor.delta,e']
  · rename_i h
    simp [MultiTensor.delta,show e a ≠ b from fun z => h ⟨a,z⟩]

variable {K : Type} [Lean.Grind.CommRing K] (h : ℕ)

def unpad : (l : List (Factor K)) → cells (h+1) l → Option (cells h l)
  | [], _ => some ()
  | _::l, z => if ha : z.1.1.val < h then
      (unpad l z.2).map (fun w => ((⟨z.1.1.val,ha⟩,z.1.2),w)) else none

theorem unpad_correct (l : List (Factor K)) (f : cells h l → K) (z : cells (h+1) l) :
    (unpad h l z).elim 0 f = axes (padding h) l f z := by
  induction l with
  | nil => rfl
  | cons a l ih =>
    change (Fin (h+1) × a.idx) × cells (h+1) l at z
    change (if ha : z.1.1.val < h then (unpad h l z.2).map
      (fun w => (((⟨z.1.1.val,ha⟩ : Fin h),z.1.2),w)) else none).elim 0 f =
      pad (fun y : Fin h × a.idx => axes (padding h) l (fun x => f (y,x)) z.2) z.1
    rw [pad]
    split
    · rename_i lt
      let y := ((⟨z.1.1.val,lt⟩ : Fin h),z.1.2)
      refine Eq.trans ?_ (ih (fun x => f (y,x)) z.2)
      cases unpad h l z.2 <;> rfl
    · rfl
end Wire

variable (R : Reserved n H (lengthAt n gs) p m W)

abbrev Suffix (d t : ℕ) :=
  Fin (radius n ^ (reserve n d - SpareCopies.digits (rows R t)))
abbrev Local (d t : ℕ) := Suffix R d t × cells (radius n+1) (rows R t)

variable (fit : t*(n+1) ≤ d*ell n^2)

def encode (a : Address n d t) :
    Suffix R d t × addresses (radius n) (SpareCopies.digits (rows R t)) × (Fin t → ℕ) :=
  let u := stripe (Nat.two_pow_pos _) (room R fit) a.1
  (u.1,u.2,Fin.val ∘ a.2)

theorem encode_inj : Function.Injective (encode R fit) := by
  intro a b e
  have f := congrArg Prod.fst e
  have s := congrArg (fun z => z.2.1) e
  have x := congrArg (fun z => z.2.2) e
  refine Prod.ext (PackedFourier.X.stripe_inj (Nat.two_pow_pos _) (room R fit) (Prod.ext f s)) ?_
  exact funext (fun i => Fin.ext (congrFun x i))

def src (z : Local R d t) : Option (Address n d t) :=
  (unpad (radius n) (rows R t) z.2).bind fun u =>
    lookup (encode R fit) (PackedFourier.X.key (D:=reserve n d) (roots R) z.1 u)

def dst (b : Address n d t) : Option (Local R d t) :=
  let c := stripe (Nat.two_pow_pos _) (room R fit) b.1
  (PackedFourier.X.layout (roots R) (rootTransform R) (order R) (Fin.val ∘ b.2)).map
    (fun z => (c.1,position (radius n+1) _ (widen (radius n) _ c.2) z))

theorem source (a : Address n d t) (s : Suffix R d t) :
    (fun z => (src R fit (s,z)).elim (0:K R.1) (MultiTensor.delta a)) =
      axes (padding (radius n)) (rows R t)
        (load (roots R) (Nat.two_pow_pos _) (room R fit) a.1 (Fin.val ∘ a.2) s) := by
  classical
  funext i
  refine Eq.trans ?_ (unpad_correct (radius n) (rows R t)
    (load (roots R) (Nat.two_pow_pos (12*ell n)) (room R fit) a.1 (Fin.val ∘ a.2) s) i)
  unfold src
  dsimp only
  cases e : unpad (radius n) (rows R t) i with
  | none => rfl
  | some z =>
    refine (lookup_delta (K:=K R.1) _ (encode_inj R fit) a
      (PackedFourier.X.key (D:=reserve n d) (roots R) s z)).trans ?_
    exact (PackedFourier.X.load_key (roots R)
      (digits_spec R.1 (pos_order R) (fit_order R).2.2).1 (Nat.two_pow_pos _)
      (room R fit) a.1 (Fin.val ∘ a.2) s z).symm

theorem destination (b : Address n d t) (y : Local R d t → K R.1) :
    (dst R fit b).elim 0 y =
    fetch (roots R) (rootTransform R) (order R) (Nat.two_pow_pos _) (room R fit) b.1
      (Fin.val ∘ b.2) (fun z => y ((stripe (Nat.two_pow_pos _) (room R fit) b.1).1,z)) := by
  unfold dst fetch
  cases PackedFourier.X.layout (roots R) (rootTransform R) (order R) (Fin.val ∘ b.2) <;> rfl

def applyBundle (v : Address n d t → K R.1) (b : Address n d t) : K R.1 :=
  (dst R fit b).elim 0 fun y =>
    Layer.run (raw (execute R t)) (fun z => (src R fit (y.1,z)).elim 0 v) y.2

theorem wiring (G : MultiState.Config t) (side : ∀ i, (G.factors i).output = .x)
    (a b : Address n d t) :
    applyBundle R fit (MultiTensor.delta a) b = MultiTensor.delta a.1 b.1 *
      PackedFourier.linear G (fun _ => rootTransform R) .x (Fin.val ∘ a.2) (Fin.val ∘ b.2) := by
  rw [applyBundle,destination]
  let s := (stripe (Nat.two_pow_pos (12*ell n)) (room R fit) b.1).1
  let transfer := fun v => fetch (roots R) (rootTransform R) (order R) (Nat.two_pow_pos (12*ell n))
    (room R fit) b.1 (Fin.val ∘ b.2) (Layer.run (raw (execute R t)) v)
  exact (congrArg transfer (source R fit a s)).trans
    (action R fit G side a.1 b.1 (Fin.val ∘ a.2) (Fin.val ∘ b.2))



section Scaling
variable {K : Type} [Lean.Grind.CommRing K] {S : Type} {P : ℕ}

private theorem mul_row (v : S → K) (z : K) (l : List (S × K)) :
    GradedExpansion.Plan.sumOn l (Layer.Row.read (scale z v)) =
      z * GradedExpansion.Plan.sumOn l (Layer.Row.read v) := by
  induction l with
  | nil => exact (Lean.Grind.Semiring.mul_zero z).symm
  | cons a l ih =>
    rw [GradedExpansion.Plan.sumOn_cons,GradedExpansion.Plan.sumOn_cons,ih,
      Lean.Grind.Semiring.left_distrib]
    exact congrArg (· + _) (show a.2*(z*v a.1) = z*(a.2*v a.1) by
      rw [← Lean.Grind.Semiring.mul_assoc,Lean.Grind.CommSemiring.mul_comm a.2 z,
        Lean.Grind.Semiring.mul_assoc])

theorem mul_run (v : S → K) (z : K) (l : List (Layer.Step K S P)) :
    Layer.run l (scale z v) = scale z (Layer.run l v) := by
  induction l generalizing v with
  | nil => rfl
  | cons a l ih =>
    have eq : Layer.applyStep a (scale z v) = scale z (Layer.applyStep a v) :=
      funext (fun i => mul_row v z ((a i).main :: (a i).extra))
    exact (congrArg (Layer.run l) eq).trans (ih _)
end Scaling

theorem mul_bundle (z : K R.1) (v : Address n d t → K R.1) :
    applyBundle R fit (scale z v) = scale z (applyBundle R fit v) := by
  have input (s : Suffix R d t) :
      (fun y => (src R fit (s,y)).elim 0 (scale z v)) =
        scale z (fun y => (src R fit (s,y)).elim 0 v) := by
    funext a
    change _ = z * (src R fit (s,a)).elim 0 v
    cases src R fit (s,a) with
    | none => exact (Lean.Grind.Semiring.mul_zero z).symm
    | some i => rfl
  funext a
  change _ = z * applyBundle R fit v a
  unfold applyBundle
  cases dst R fit a with
  | none => exact (Lean.Grind.Semiring.mul_zero z).symm
  | some i =>
    have eq := (congrArg (Layer.run (raw (execute R t))) (input i.1)).trans (mul_run _ _ _)
    exact congrFun eq i.2

theorem wiring_mul (G : MultiState.Config t) (side : ∀ i, (G.factors i).output = .x)
    (z : K R.1) (i j : Fin (reserved n d))
    (x w : Fin t → Fin (reservation n (2^n))) :
    applyBundle R fit (fun y => if i = y.1 ∧ x = y.2 then z else 0) (j,w) =
      z * (MultiTensor.delta i j *
        (List.ofFn (fun k => (rootTransform R).weight (G.factors k) .x
          (x k).val (w k).val)).prod) := by
  have eq : (fun y : Address n d t => if i = y.1 ∧ x = y.2 then z else 0) =
      scale z (MultiTensor.delta (i,x)) := by
    funext a
    simp only [scale,MultiTensor.delta,Prod.ext_iff]
    split <;> simp [Lean.Grind.Semiring.mul_one,Lean.Grind.Semiring.mul_zero]
  rw [eq,mul_bundle]
  exact congrArg (z * ·) (wiring R fit G side (i,x) (j,w))

end
end ThinMatmul.IntegralAlgebra.Initial
