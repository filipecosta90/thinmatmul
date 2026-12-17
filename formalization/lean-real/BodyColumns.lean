import IntegralRootSteps
import IntegralBody
import ThinMatmul.SingleRunCap

/-!
# Cartesian column transforms

Every occupied column uses exactly its chosen order. Evaluation wires
are embedded in the larger reserved array after the last transform.
One layer per column suffices for the two vector legs. The same
construction also gives the coefficients of the matrix leg.
-/
namespace ThinMatmul.IntegralAlgebra.BodyColumns
open IntegralLayers (Factor Coeff raw cleared exponent)
open PackedRestriction (Row Slot Eval Dimensions Wire)
open Panel (total total_congr)
open SmoothOrders (orders)
noncomputable section
open Classical
attribute [local instance] Lean.Grind.Semiring.natCast

variable {m C b k n d : ℕ} {hm : 0 < m} {S T U V : Type}

def along (proj : T → S) (put : T → S → T)
    (f : Factor (extension hm).h (m : E m) S C) :
    Factor (extension hm).h (m : E m) T C where
  exponent := f.exponent
  rows z := (f.rows (proj z)).map (put z)

theorem along_eval (proj : T → S) (put : T → S → T) (j : S → T)
    (p : ∀ i, proj (j i) = i) (q : ∀ i, put (j i) = j) (fs : StepList hm S C)
    (v : T → K hm) (i : S) :
    Layer.run (raw (fs.map (along proj put))) v (j i) =
      Layer.run (raw fs) (fun k => v (j k)) i := by
  induction fs generalizing v with
  | nil => rfl
  | cons f fs ih =>
    change Layer.run (raw (fs.map (along proj put))) (Layer.applyStep (along proj put f).raw v) _ =
      Layer.run (raw fs) (Layer.applyStep f.raw (fun k => v (j k))) _
    rw [ih]
    apply congrArg (fun x => Layer.run (raw fs) x i)
    funext k
    have h : (along proj put f).raw (j k) = (f.raw k).map j := by
      simp only [Factor.raw,IntegralLayers.coeffs,along,p,q,Layer.Row.map,List.map_map,Function.comp_def]
    rw [Layer.applyStep,h,Layer.Row.eval_map]
    rfl

theorem along_bits (proj : T → S) (put : T → S → T) (fs : StepList hm S C)
    (h : ∀ f ∈ cleared fs, EdgeBits m b f) :
    ∀ f ∈ cleared (fs.map (along proj put)), EdgeBits m b f := by
  intro f hf z e he
  obtain ⟨u,hu,rfl⟩ := List.mem_map.mp hf
  obtain ⟨g,hg,rfl⟩ := List.mem_map.mp hu
  have bit := h _ (List.mem_map.mpr ⟨g,hg,rfl⟩) (proj z)
  rcases List.mem_cons.mp he with rfl | he
  · exact bit _ List.mem_cons_self
  · obtain ⟨a,ha,rfl⟩ := List.mem_map.mp he
    obtain ⟨v,hv,rfl⟩ := List.mem_map.mp ha
    exact bit _ (List.mem_cons_of_mem _ (List.mem_map.mpr ⟨v,hv,rfl⟩))

def hit {S : Type} (x y : S) : K hm := if x = y then 1 else 0

structure Action (hm : 0 < m) (C b n k : ℕ) (ok : U → Prop)
    (M : U → S → K hm) where
  place : U → S
  fs : StepList hm S C
  depth : fs.length = n
  exp : exponent fs = k
  bits : ∀ f ∈ cleared fs, EdgeBits m b f
  eval : ∀ {I : Type} (xs : List I) (a : I → U) (_ : ∀ i ∈ xs, ok (a i))
    (v : I → K hm) (t : S),
    Layer.run (raw fs) (fun z => total xs fun i => v i * hit (place (a i)) z) t =
      total xs fun i => v i * M (a i) t

namespace Action
variable {ok : U → Prop} {M : U → S → K hm} {N : U → T → K hm} {n' k' : ℕ}

def join (A : Action hm C b n k ok M) (B : Action hm C b n' k' ok N) :
    Action hm C b (n+n') (k+k') ok (fun i z => M i z.1 * N i z.2 : U → S × T → K hm) where
  place i := (A.place i,B.place i)
  fs := A.fs.map (along Prod.fst (fun z x => (x,z.2))) ++
    B.fs.map (along Prod.snd (fun z x => (z.1,x)))
  depth := by simp [A.depth,B.depth]
  exp := by simp [exponent,Function.comp_def,along,← A.exp,← B.exp]
  bits := by
    intro f hf
    rw [cleared,List.map_append] at hf
    exact (List.mem_append.mp hf).elim (along_bits _ _ _ A.bits f) (along_bits _ _ _ B.bits f)
  eval := by
    intro I xs a h v t
    rw [raw,List.map_append,Layer.run_append]
    rw [show ∀ fs : StepList hm (S × T) C, List.map Factor.raw fs = raw fs from fun _ => rfl]
    let u := fun z : S × T => total xs (fun i => v i * hit
      (A.place (a i),B.place (a i)) z)
    have hx (x : S) (y : T) :
        Layer.run (raw (A.fs.map (along Prod.fst (fun z x => (x,z.2))))) u (x,y) =
          total xs (fun i => (v i * M (a i) x) * hit (B.place (a i)) y) := by
      rw [along_eval _ _ (fun w => (w,y)) (fun _ => rfl) (fun _ => rfl)]
      have he : (fun w => u (w,y)) = fun w => total xs (fun i =>
          (v i * hit (B.place (a i)) y) * hit (A.place (a i)) w) := by
        funext w
        apply total_congr
        intro i _
        simp only [hit,Prod.mk.injEq]
        split_ifs <;> simp_all only [Lean.Grind.Semiring.mul_one,
          Lean.Grind.Semiring.mul_zero] <;> grind
      rw [he,A.eval xs a h]
      apply total_congr
      intro i _
      grind
    rw [along_eval _ _ (fun w => (t.1,w)) (fun _ => rfl) (fun _ => rfl)]
    refine Eq.trans (congrArg (fun y => Layer.run (raw B.fs) y t.2)
      (funext (hx t.1))) ?_
    rw [B.eval xs a h]
    exact total_congr _ fun i _ => Lean.Grind.Semiring.mul_assoc ..

def adapt {ok' : V → Prop} {M' : V → S → K hm} (A : Action hm C b n k ok M)
    (f : V → U) (ho : ∀ i, ok' i → ok (f i)) (eq : ∀ i, ok' i → ∀ z, M (f i) z = M' i z) :
    Action hm C b n k ok' M' where
  place i := A.place (f i)
  fs := A.fs
  depth := A.depth
  exp := A.exp
  bits := A.bits
  eval xs a h v t := by
    refine (A.eval xs (fun i => f (a i)) (fun i hi => ho _ (h i hi)) v t).trans ?_
    exact total_congr xs fun i hi => congrArg (_ * ·) (eq _ (h i hi) t)

def empty (hm : 0 < m) (C b : ℕ) (ok : U → Prop) :
    Action hm C b 0 0 ok (fun _ (_ : Unit) => 1) where
  place _ := ()
  fs := []
  depth := rfl
  exp := rfl
  bits := by simp [cleared]
  eval := by
    intro I xs a h v t
    cases t
    change total xs _ = _
    simp only [hit,ite_true]

abbrev Entry (hm : 0 < m) (k : ℕ) := Coeff (extension hm).h (m : E m) k

def factor (hn : n ≤ C) (f : Fin n → Fin n → Entry hm k) :
    Factor (extension hm).h (m : E m) (Fin n) C where
  exponent := k
  rows x := {
    main := (x, Coeff.integral _ _ _ 0)
    extra := (List.finRange n).map (fun i => (i,f i x))
    fit := by simpa }

def single (hn : n ≤ C) (f : Fin n → Fin n → Entry hm k)
    (ht : ∀ i j, Height (orders m) (f i j).cleared (2^b)) :
    Action hm C b 1 k (fun _ => True) (fun i j => (f i j).raw) where
  place := id
  fs := [factor hn f]
  depth := rfl
  exp := rfl
  bits := by
    intro z hz x e he
    obtain rfl := List.mem_singleton.mp hz
    rcases List.mem_cons.mp he with rfl|he
    · simp only [Factor.cleared,factor,IntegralLayers.coeffs,Coeff.integral,
        Lean.Grind.Semiring.mul_zero]
      exact Height.zero _ _
    · obtain ⟨a,ha,rfl⟩ := List.mem_map.mp he
      obtain ⟨i,_,rfl⟩ := List.mem_map.mp ha
      exact ht _ _
  eval := by
    intro I xs a h v t
    let y := fun p => total xs fun i => v i * hit (a i) p
    have step : Layer.applyStep (factor hn f).raw y t =
        total (List.finRange n) (fun z => (f z t).raw * y z) := by
      simp only [Layer.applyStep,Layer.Row.eval,Layer.Row.read,Factor.raw,IntegralLayers.coeffs,
        factor,Coeff.integral,(extension hm).h.zero,Lean.Grind.Semiring.zero_mul,
        GradedExpansion.Plan.sumOn,total,List.map_map]
      rw [Lean.Grind.Semiring.add_comm,Lean.Grind.Semiring.add_zero]
      rfl
    refine step.trans ?_
    simp only [y,← BatchRestriction.pull]
    rw [Panel.exchange]
    apply total_congr
    intro i _
    refine Eq.trans ?_ (BatchRestriction.select _ (List.nodup_finRange _) (a i)
      (List.mem_finRange _) (fun _ => v i * (f (a i) t).raw))
    apply total_congr
    intro z _
    by_cases e : a i = z
    · subst z
      simp only [hit,ite_true,Lean.Grind.Semiring.mul_one]
      exact Lean.Grind.CommSemiring.mul_comm ..
    · simp [hit,e,Lean.Grind.Semiring.mul_zero]

end Action

open Action (Entry)
open RootSteps (combined combined_eq combined_monomial)
open PackedFourier (Table forward backward)

def inv (hm : 0 < m) (n : ℕ) : Entry hm 1 where
  raw := (extension hm).c * ((m/n : ℕ) : K hm)
  cleared := ((m/n : ℕ) : E m)
  eq := by
    rw [Lean.Grind.Semiring.pow_one,← Lean.Grind.Semiring.mul_assoc,
      Lean.Grind.CommSemiring.mul_comm ((extension hm).h.map _), (extension hm).unit,
      Lean.Grind.Semiring.one_mul,IntegralLayers.FourierPower.cast]

def power (hm : 0 < m) (l : List (Part m)) (x : ℕ) : Entry hm 0 :=
  Coeff.integral _ _ _ (combined l ^ x)

theorem power_raw (hm : 0 < m) (l : List (Part m)) (x : ℕ) :
    (power hm l x).raw = Fourier.root (l.map (digit hm)) ^ x := by
  simp only [power,Coeff.integral,IntegralLayers.map_pow,combined_eq]

theorem power_bits (hm : 0 < m) (l : List (Part m)) (x : ℕ) :
    Height (orders m) (power hm l x).cleared 1 := by
  simp only [power,Coeff.integral,Lean.Grind.Semiring.pow_zero,Lean.Grind.Semiring.one_mul]
  exact ((combined_monomial _).pow _).height

theorem inv_bits (hm : 0 < m) (l : List (Part m)) (x n : ℕ) :
    Height (orders m) ((inv hm n).times (power hm l x)).cleared m :=
  ((power_bits hm l x).natural (m/n)).weaken (by rw [one_mul]; exact Nat.div_le_self ..)

variable {P : Dimensions} {ok : U → Prop}

structure Ready (hm : 0 < m) (C b : ℕ) (P : Dimensions) (d : ℕ) (q : Table (K hm) P d) where
  sized : m ≤ 2^b
  pos : ∀ a i, i < d → 0 < P a i
  cap : ∀ a i, i < d → P a i ≤ C
  roots : ∀ a i, i < d → ∃ l : List (Part m), q.root a i = Fourier.root (l.map (digit hm))
  inv : ∀ a i, i < d → q.inv a i = (BodyColumns.inv hm (P a i)).raw

namespace Ready
variable {q : Table (K hm) P d} (r : Ready hm C b P d q) (a : Fin 3) (x : U → Row)


def readOne (fits : ∀ i, ok i → ∀ j < d, (x i j).toNat < P a j) (k : ℕ) (h : k < d) :
    Action hm C b 1 0 ok
      (fun i (j : Fin (P a k)) => forward (q.root a k) (x i k).toNat j) := by
  let l := (r.roots a k h).choose
  let p := fun i => (⟨(x i k).toNat % P a k,Nat.mod_lt _ (r.pos a k h)⟩ : Fin (P a k))
  let A := Action.single (b:=b) (r.cap a k h)
    (fun i j => power hm l (j.val*i.val))
    (fun _ _ => (power_bits hm l _).weaken (Nat.two_pow_pos _))
  refine A.adapt p (fun _ _ => trivial) ?_
  intro i hi j
  rw [power_raw,forward,(r.roots a k h).choose_spec]
  simp only [p,Nat.mod_eq_of_lt (fits i hi k h),l]

def inverseOne (fits : ∀ i, ok i → ∀ j < d, (x i j).toNat < P a j) (k : ℕ) (h : k < d) :
    Action hm C b 1 1 ok
      (fun i (j : Fin (P a k)) => backward (q.root a k) (q.inv a k) (x i k).toNat j) := by
  let l := (r.roots a k h).choose
  let p := fun i => (⟨(x i k).toNat % P a k,Nat.mod_lt _ (r.pos a k h)⟩ : Fin (P a k))
  let A := Action.single (b:=b) (r.cap a k h)
    (fun i j => (BodyColumns.inv hm (P a k)).times (power hm l ((Fourier.J i).val*j.val)))
    (fun _ _ => (inv_bits hm l _ _).weaken r.sized)
  refine A.adapt p (fun _ _ => trivial) ?_
  intro i hi j
  have hp : p i = ⟨(x i k).toNat,fits i hi k h⟩ := Fin.ext (Nat.mod_eq_of_lt (fits i hi k h))
  rw [hp,backward,dite_eq_left (fits i hi k h),Fourier.entry,(r.roots a k h).choose_spec,
    r.inv a k h]
  exact congrArg (_ * ·) (power_raw hm l _)

def readCols (fits : ∀ i, ok i → ∀ j < d, (x i j).toNat < P a j) (w : ℕ) (h : w ≤ d) :
    Action hm C b w 0 ok (fun i (t : Eval (P a) w) => q.read a (x i) t) := by
  induction w with
  | zero => exact Action.empty hm C b ok
  | succ k ih =>
    exact (ih (by omega)).join (r.readOne a x fits k h)

def inverseCols (fits : ∀ i, ok i → ∀ j < d, (x i j).toNat < P a j) (w : ℕ) (h : w ≤ d) :
    Action hm C b w w ok (fun i (t : Eval (P a) w) => q.recover a (x i) t) := by
  induction w with
  | zero => exact Action.empty hm C b ok
  | succ k ih =>
    exact (ih (by omega)).join (r.inverseOne a x fits k h)


theorem read_equal (fits : ∀ i, ok i → ∀ j < d, (x i j).toNat < P a j) (w : ℕ) (h : w ≤ d)
    {i i' : U} (hi : ok i) (hi' : ok i')
    (eq : (r.readCols a x fits w h).place i = (r.readCols a x fits w h).place i') :
    ∀ j < w, (x i j).toNat = (x i' j).toNat := by
  induction w with
  | zero => intro j hj; omega
  | succ w ih =>
    intro j hj
    rw [readCols] at eq
    obtain ⟨p,q⟩ := Prod.mk.inj eq
    by_cases e : j = w
    · subst j
      have y : (x i w).toNat % P a w = (x i' w).toNat % P a w := congrArg Fin.val q
      rwa [Nat.mod_eq_of_lt (fits _ hi _ h),Nat.mod_eq_of_lt (fits _ hi' _ h)] at y
    · exact ih (by omega) p j (by omega)

theorem inverse_equal (fits : ∀ i, ok i → ∀ j < d, (x i j).toNat < P a j) (w : ℕ) (h : w ≤ d)
    {i i' : U} (hi : ok i) (hi' : ok i')
    (eq : (r.inverseCols a x fits w h).place i = (r.inverseCols a x fits w h).place i') :
    ∀ j < w, (x i j).toNat = (x i' j).toNat := by
  induction w with
  | zero => intro j hj; omega
  | succ w ih =>
    intro j hj
    rw [inverseCols] at eq
    obtain ⟨p,q⟩ := Prod.mk.inj eq
    by_cases e : j = w
    · subst j
      have y : (x i w).toNat % P a w = (x i' w).toNat % P a w := congrArg Fin.val q
      rwa [Nat.mod_eq_of_lt (fits _ hi _ h),Nat.mod_eq_of_lt (fits _ hi' _ h)] at y
    · exact ih (by omega) p j (by omega)

open PackedRestriction (box positions box_spec plus)
open MultiTensor (member)
open PackedReserve (Within)

variable {A L : Dimensions}
structure Room (A L P : Dimensions) (d : ℕ) where
  pos : ∀ a i, 0 < A a i ∧ 0 < L a i
  fits : Within d (plus A L) P

def valid (d : ℕ) (A L : Dimensions) (a : Fin 3) (x : Slot) := x ∈ positions d A L a

theorem Room.first (e : Room A L P d) (a : Fin 3) (x : Slot) (hx : valid d A L a x) :
    ∀ i < d, (x.1 i).toNat < P a i := by
  intro i hi
  have := (box_spec.mp (member hx).1).1 i hi
  have := (e.pos a i).2
  have := e.fits a i hi
  unfold plus at this
  omega

theorem Room.second (e : Room A L P d) (a : Fin 3) (x : Slot) (hx : valid d A L a x) :
    ∀ i < d, (x.2.1 i).toNat < P (a+2) i := by
  intro i hi
  have := (box_spec.mp (member (member hx).2).1).1 i hi
  have := (e.pos (a+2) i).1
  have := e.fits (a+2) i hi
  unfold plus at this
  omega

theorem Room.third (e : Room A L P d) (a : Fin 3) (x : Slot) (hx : valid d A L a x) :
    ∀ i < d, (x.2.2 i).toNat < P (a+1) i := by
  intro i hi
  have := (box_spec.mp (member (member hx).2).2).1 i hi
  have := e.fits (a+1) i hi
  omega

private theorem row_eq {F : ℕ → ℕ} {x y : Row} (hx : x ∈ box F d) (hy : y ∈ box F d)
    (eq : ∀ j < d, (x j).toNat = (y j).toNat) : x = y := by
  funext j
  by_cases h : j < d
  · have := (box_spec.mp hx).1 j h
    have := (box_spec.mp hy).1 j h
    have := eq j h
    omega
  · rw [(box_spec.mp hx).2 _ (by omega),(box_spec.mp hy).2 _ (by omega)]

variable (e : Room A L P d)

def X : Action hm C b (d+(d+d)) (0+(d+0)) (valid d A L 0) q.atX :=
  ((r.readCols 0 Prod.fst (e.first 0) d le_rfl).join
    ((r.inverseCols 1 (fun x => x.2.2) (e.third 0) d le_rfl).join
      (r.readCols 2 (fun x => x.2.1) (e.second 0) d le_rfl))).adapt id
        (fun _ h => h) (by intros; unfold Table.atX; simp only [id]; grind)

def Y : Action hm C b (d+(d+d)) (0+(0+d)) (valid d A L 1) q.atY :=
  ((r.readCols 0 (fun x => x.2.1) (e.second 1) d le_rfl).join
    ((r.readCols 1 Prod.fst (e.first 1) d le_rfl).join
      (r.inverseCols 2 (fun x => x.2.2) (e.third 1) d le_rfl))).adapt id
        (fun _ h => h) (by intros; unfold Table.atY; simp only [id]; grind)

def Z : Action hm C b (d+(d+d)) (d+(0+0)) (valid d A L 2) q.atZ :=
  ((r.inverseCols 0 (fun x => x.2.2) (e.third 2) d le_rfl).join
    ((r.readCols 1 (fun x => x.2.1) (e.second 2) d le_rfl).join
      (r.readCols 2 Prod.fst (e.first 2) d le_rfl))).adapt id
        (fun _ h => h) (by intros; unfold Table.atZ; simp only [id]; grind)


theorem X_inj {x y : Slot} (hx : valid d A L 0 x) (hy : valid d A L 0 y)
    (eq : (r.X e).place x = (r.X e).place y) : x = y := by
  obtain ⟨p,h⟩ := Prod.mk.inj eq
  obtain ⟨q,r'⟩ := Prod.mk.inj h
  exact Prod.ext (row_eq (member hx).1 (member hy).1
    (r.read_equal _ _ (e.first 0) d le_rfl hx hy p)) (Prod.ext
      (row_eq (member (member hx).2).1 (member (member hy).2).1
        (r.read_equal _ _ (e.second 0) d le_rfl hx hy r'))
      (row_eq (member (member hx).2).2 (member (member hy).2).2
        (r.inverse_equal _ _ (e.third 0) d le_rfl hx hy q)))

theorem Y_inj {x y : Slot} (hx : valid d A L 1 x) (hy : valid d A L 1 y)
    (eq : (r.Y e).place x = (r.Y e).place y) : x = y := by
  obtain ⟨p,h⟩ := Prod.mk.inj eq
  obtain ⟨q,r'⟩ := Prod.mk.inj h
  exact Prod.ext (row_eq (member hx).1 (member hy).1
    (r.read_equal _ _ (e.first 1) d le_rfl hx hy q)) (Prod.ext
      (row_eq (member (member hx).2).1 (member (member hy).2).1
        (r.read_equal _ _ (e.second 1) d le_rfl hx hy p))
      (row_eq (member (member hx).2).2 (member (member hy).2).2
        (r.inverse_equal _ _ (e.third 1) d le_rfl hx hy r')))

theorem Z_inj {x y : Slot} (hx : valid d A L 2 x) (hy : valid d A L 2 y)
    (eq : (r.Z e).place x = (r.Z e).place y) : x = y := by
  obtain ⟨p,h⟩ := Prod.mk.inj eq
  obtain ⟨q,r'⟩ := Prod.mk.inj h
  exact Prod.ext (row_eq (member hx).1 (member hy).1
    (r.read_equal _ _ (e.first 2) d le_rfl hx hy r')) (Prod.ext
      (row_eq (member (member hx).2).1 (member (member hy).2).1
        (r.read_equal _ _ (e.second 2) d le_rfl hx hy q))
      (row_eq (member (member hx).2).2 (member (member hy).2).2
        (r.inverse_equal _ _ (e.third 2) d le_rfl hx hy p)))

end Ready

namespace Action
variable {ok : U → Prop} {M : U → S → K hm}
    (j : S → T) (inj : Function.Injective j)

def pad (v : S → K hm) (t : T) : K hm :=
  if h : ∃ i, j i = t then v h.choose else 0

include inj in
theorem pad_image (v : S → K hm) (x : S) : pad j v (j x) = v x := by
  have h : ∃ i, j i = j x := ⟨x,rfl⟩
  rw [pad,dite_eq_left h,inj h.choose_spec]

def extend (f : Factor (extension hm).h (m : E m) S C) :
    Factor (extension hm).h (m : E m) T C where
  exponent := f.exponent
  rows t := if h : ∃ i, j i = t then (f.rows h.choose).map j else
    Layer.Row.single t (Coeff.integral _ _ _ 0)

theorem extend_bits (fs : StepList hm S C) (bits : ∀ f ∈ cleared fs, EdgeBits m b f) :
    ∀ f ∈ cleared (fs.map (extend j)), EdgeBits m b f := by
  intro f hf z e he
  obtain ⟨u,hu,rfl⟩ := List.mem_map.mp hf
  obtain ⟨g,hg,rfl⟩ := List.mem_map.mp hu
  simp only [Factor.cleared,IntegralLayers.coeffs,extend] at he
  split at he
  · rename_i h
    have bit := bits _ (List.mem_map.mpr ⟨g,hg,rfl⟩) h.choose
    rcases List.mem_cons.mp he with rfl|he
    · exact bit _ List.mem_cons_self
    · obtain ⟨a,ha,rfl⟩ := List.mem_map.mp he
      obtain ⟨v,hv,rfl⟩ := List.mem_map.mp ha
      exact bit _ (List.mem_cons_of_mem _ (List.mem_map.mpr ⟨v,hv,rfl⟩))
  · obtain rfl := List.mem_singleton.mp he
    simp only [Layer.Row.single,Coeff.integral,Lean.Grind.Semiring.mul_zero]
    exact Height.zero _ _

include inj in
theorem extend_run (fs : StepList hm S C) (v : S → K hm) :
    Layer.run (raw (fs.map (extend j))) (pad j v) = pad j (Layer.run (raw fs) v) := by
  induction fs generalizing v with
  | nil => rfl
  | cons f fs ih =>
    have h : Layer.applyStep (extend j f).raw (pad j v) = pad j (Layer.applyStep f.raw v) := by
      funext t
      by_cases h : ∃ i, j i = t
      · obtain ⟨i,rfl⟩ := h
        have he : ∃ u, j u = j i := ⟨i,rfl⟩
        have e : (extend j f).raw (j i) = (f.raw i).map j := by
          simp only [Factor.raw,IntegralLayers.coeffs,extend,dite_eq_left he,inj he.choose_spec,
            Layer.Row.map,List.map_map,Function.comp_def]
        rw [pad_image j inj,Layer.applyStep,e,Layer.Row.eval_map]
        exact congrArg (f.raw i).eval (funext fun x => pad_image j inj v x)
      · simp only [Layer.applyStep,Factor.raw,IntegralLayers.coeffs,extend,dite_eq_right h,
          Layer.Row.single,Layer.Row.eval,Coeff.integral,(extension hm).h.zero,Layer.Row.read,
          Lean.Grind.Semiring.zero_mul,pad,GradedExpansion.Plan.sumOn,List.map_nil,List.sum_nil,
          Lean.Grind.Semiring.add_zero]
    change Layer.run (raw (fs.map (extend j))) (Layer.applyStep (extend j f).raw (pad j v)) = _
    rw [h,ih]
    rfl

def reserve (inj : Function.Injective j) (A : Action hm C b n k ok M) :
    Action hm C b n k ok (fun i => pad j (M i)) where
  fs := A.fs.map (extend j)
  place i := j (A.place i)
  depth := by simp [A.depth]
  exp := by simp [exponent,extend,Function.comp_def,← A.exp]
  bits := extend_bits j A.fs A.bits
  eval := by
    intro I xs a ha v t
    let x := fun z => total xs (fun i => v i * hit (A.place (a i)) z)
    have init : (fun z => total xs (fun i => v i * hit (j (A.place (a i))) z)) = pad j x := by
      funext z
      by_cases h : ∃ u, j u = z
      · obtain ⟨u,rfl⟩ := h
        simp only [pad_image j inj,x,hit,inj.eq_iff]
      · have ne (u : S) : j u ≠ z := fun e => h ⟨u,e⟩
        rw [pad,dite_eq_right h]
        simp only [hit,ne,ite_false,Lean.Grind.Semiring.mul_zero,Panel.total_zero]
    rw [init,extend_run j inj]
    by_cases h : ∃ u, j u = t
    · obtain ⟨u,rfl⟩ := h
      simp only [pad_image j inj,x,A.eval xs a ha]
    · simp only [pad,dite_eq_right h,Lean.Grind.Semiring.mul_zero,Panel.total_zero]

end Action

open PackedRestriction (positions positions_nd)
open PackedReserve (Within embed embed_inj)
open Ready (valid Room)
variable {A L R : Dimensions} {a : Fin 3} {q : Table (K hm) P d}

structure Grid (hm : 0 < m) (C b d : ℕ) (A L P R : Dimensions)
    (cap : Within d P R) (a : Fin 3) (f : Slot → Wire P d → K hm)
    extends Action hm C b (3*d) d (valid d A L a) (fun i => Action.pad (embed cap) (f i)) where
  distinct : ∀ x ∈ positions d A L a, ∀ y ∈ positions d A L a, place x = place y → x = y

namespace Grid
variable {cap : Within d P R} {f : Slot → Wire P d → K hm}

def make (cap : Within d P R) (z : Action hm C b n k (valid d A L a) f)
    (p : n = 3*d) (u : k = d)
    (nd : ∀ x ∈ positions d A L a, ∀ y ∈ positions d A L a, z.place x = z.place y → x = y) :
    Grid hm C b d A L P R cap a f := by
  subst n k
  exact ⟨Action.reserve _ (embed_inj cap) z,
    fun x hx y hy e => nd x hx y hy (embed_inj cap e)⟩

variable (g : Grid hm C b d A L P R cap a f)

def load (data : Slot → K hm) (z : Wire R d) : K hm :=
  if h : ∃ x ∈ positions d A L a, g.place x = z then data h.choose else 0

theorem using_load (data : Slot → K hm) (z : Wire R d) :
    g.load data z = total (positions d A L a) (fun i => data i * hit (g.place i) z) := by
  unfold load
  split
  · rename_i h
    have hv := h.choose_spec
    refine Eq.trans (MultiTensor.pick _ (positions_nd ..) _ hv.1 data).symm ?_
    apply total_congr
    intro i hi
    have e : g.place i = z ↔ h.choose = i :=
      ⟨fun e => g.distinct _ hv.1 _ hi (hv.2.trans e.symm),fun e => e ▸ hv.2⟩
    simp only [MultiTensor.delta,hit,e]
    exact Lean.Grind.CommSemiring.mul_comm ..
  · rename_i h
    refine Eq.trans (Panel.total_zero (positions d A L a)).symm ?_
    apply total_congr
    intro i hi
    have ne : g.place i ≠ z := fun e => h ⟨i,hi,e⟩
    simp [hit,ne,Lean.Grind.Semiring.mul_zero]

theorem active (data : Slot → K hm) (t : Wire P d) :
    Layer.run (raw g.fs) (g.load data) (embed cap t) =
      total (positions d A L a) (fun i => f i t * data i) := by
  rw [funext (g.using_load data)]
  refine (g.eval _ id (fun _ h => h) data _).trans ?_
  apply total_congr
  intro i _
  rw [Action.pad_image _ (embed_inj cap)]
  exact Lean.Grind.CommSemiring.mul_comm ..

theorem unused (data : Slot → K hm) (z : Wire R d) (h : ∀ t, embed cap t ≠ z) :
    Layer.run (raw g.fs) (g.load data) z = 0 := by
  rw [funext (g.using_load data)]
  refine (g.eval _ id (fun _ h => h) data _).trans ?_
  have ne : ¬ ∃ i, embed cap i = z := fun ⟨i,e⟩ => h i e
  simp only [Action.pad,dite_eq_right ne,Lean.Grind.Semiring.mul_zero,Panel.total_zero]

end Grid

namespace Ready
variable (r : Ready hm C b P d q) (e : Room A L P d) (cap : Within d P R)

def left : Grid hm C b d A L P R cap 0 q.atX :=
  Grid.make cap (r.X e) (by omega) (by omega) (fun _ h _ k => r.X_inj e h k)

def right : Grid hm C b d A L P R cap 1 q.atY :=
  Grid.make cap (r.Y e) (by omega) (by omega) (fun _ h _ k => r.Y_inj e h k)

def out : Grid hm C b d A L P R cap 2 q.atZ :=
  Grid.make cap (r.Z e) (by omega) (by omega) (fun _ h _ k => r.Z_inj e h k)

end Ready

open SmoothOrders (Reserved needed lengthAt)
open SingleRun (Three columns radix price)
open PackedHistory (Batch)
open Population (ell r)
open PackedBranch (Shapes)
open PackedFourier (Ticket)

section Actual
variable {D M H p : ℕ} {a : Three n D M} {ts : List Ticket}
  {F G : Shapes (2*D)} {w : needed n a.lists → ℕ}
  (b₀ : Prepared n D M a ts F G)
  (res : Reserved n H (lengthAt n a.lists) p m w)
  {l : List Batch} (hl : l ∈ a.lists)

def width (D : ℕ) := 2^(1000*D+1)

include b₀ in
theorem cap (i : Fin 3) (j : ℕ) (hj : j < columns (radix n) l) :
    (padded_group res l hl).P i j ≤ width D := by
  have bound := (SingleRun.transform_cap a b₀.hn b₀.hm b₀.hd b₀.hu
    (call_length hl i hj)).1
  refine le_trans ((padded_group res l hl).cap _ _ hj) ?_
  have sc : n*ell n^2 ≤ D := by
    rw [sq,← Nat.mul_assoc]
    exact le_trans (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ (SingleRun.ell_le_r n))) b₀.hd
  have step := le_trans bound (Nat.pow_le_pow_right (by decide : 0 < 2)
    (show 1000*n*(ell n)^2 ≤ 1000*D by rw [Nat.mul_assoc]; exact Nat.mul_le_mul_left _ sc))
  unfold PackedReserve.reserve PackedReserve.bar width
  rw [Nat.pow_succ 2 (1000*D)]
  have := Nat.div_le_self (SingleRun.out n l i j) (n^20)
  omega

include b₀ in
theorem actual (size : m ≤ 2^b) :
    Ready res.1 (width D) b (padded_group res l hl).P (columns (radix n) l)
      (padded_group res l hl).q where
  sized := size
  pos i j h := by
    obtain ⟨x,y⟩ := SingleRun.positive n l i j
    refine lt_of_lt_of_le ?_ ((padded_group res l hl).room i j h)
    unfold SingleRun.out PackedRestriction.plus
    omega
  cap := cap b₀ res hl
  roots i j h := by
    simp only [padded_group,table,dite_eq_left h,digits]
    exact ⟨_,rfl⟩
  inv _ _ _ := rfl

theorem room : Room (SingleRun.left n l) (SingleRun.right n l) (padded_group res l hl).P
    (columns (radix n) l) :=
  ⟨SingleRun.positive n l,(padded_group res l hl).room⟩

private theorem one_group {ls : SingleRun.Lists} (h : l ∈ ls) :
    3*columns (radix n) l ≤ SingleRun.integers n ls := by
  induction ls with
  | nil => contradiction
  | cons g gs ih =>
    rw [show SingleRun.integers n (g::gs) = 3*columns (radix n) g + SingleRun.integers n gs by rfl]
    rcases List.mem_cons.mp h with rfl|h
    · exact Nat.le_add_right _ _
    · exact Nat.le_trans (ih h) (Nat.le_add_left _ _)

include b₀ hl in
theorem group_cost (s : Schedule S) :
    Layer.Sparse.vectorCost s (width D) (3*columns (radix n) l) ≤ s.size * 2^(1004*D+4) := by
  have total := (SingleRun.order_budget a (le_trans (by decide) b₀.hn) b₀.hm b₀.hd b₀.hu).1
  rw [(SingleRun.calls_all n a.lists).1] at total
  have count : 3*columns (radix n) l ≤ 27*D :=
    le_trans (one_group hl) (le_trans (Nat.le_mul_of_pos_right _ (Population.ell_pos n)) total)
  have h : width D + 1 ≤ 2^(1000*D+2) := by
    rw [width,Nat.pow_succ _ (1000*D+1)]
    have := Nat.two_pow_pos (1000*D+1)
    omega
  apply Nat.mul_le_mul_left
  calc
    _ ≤ 2^2 * 2^(1000*D+2) * (2^5*2^D) :=
      Nat.mul_le_mul (Nat.mul_le_mul (by decide) h)
        (le_trans count (Nat.mul_le_mul (by decide) (Nat.le_of_lt Nat.lt_two_pow_self)))
    _ = 2^(2+(1000*D+2)+(5+D)) := by rw [Nat.pow_add 2 (2+(1000*D+2)),Nat.pow_add 2 2,Nat.pow_add 2 5 D]
    _ ≤ 2^(1004*D+4) := by
      have d2 : 2 ≤ D := by
        have hn := b₀.hn
        have h1 := Nat.le_mul_of_pos_right n (Population.mesh_size (le_trans (by decide) b₀.hn)).1
        have h2 := Nat.le_mul_of_pos_right (n*r n) (Population.ell_pos n)
        have h3 := b₀.hd
        omega
      exact Nat.pow_le_pow_right (by decide) (by omega)

end Actual

open PackedBranch (Group Job Dots config batches times volume finalDots allocate)
open PackedRestriction (Wide sizes Tag tags plus box)
open PackedFourier (auxOn)
open PackedHistory (all)
open MultiState (schedule Shape)
open Body (staged wiresOf)
open ScanCircuit (sumOn)

section Physical
variable {s I H B : ℕ} {bs : List (List Job)} {V : Dots} {F G : Shapes s}
  (g : Group s H bs V F G) (pos : 0 < H) (hb : 4 ≤ B)
  (enough : Wide B (batches bs) d) (small : ∀ b ∈ batches bs, b.s ≤ B)
  (reader : Group.Reader (K hm))
  (q : Table (K hm) P d) (room : Within d (plus (sizes B (batches bs)) L) P)
  (cap : Within d P R)

theorem runX (z : Grid hm C b d (sizes B (batches bs)) L P R cap 0 q.atX)
    (x : (config (I/(wiresOf B (batches bs) R d).length) V F).X)
    (hx : x ∈ schedule _ _ _ (Shape.x ∘ F))
    (j : Tag (batches bs)) (hj : j ∈ tags B (batches bs)) (t : Wire P d)
    (data : (config (I/(wiresOf B (batches bs) R d).length*(all (batches bs)).length)
      (times (finalDots H bs V) (volume d L)) G).X → K hm) :
    let I' := I/(wiresOf B (batches bs) R d).length
    let cs := ((config (I'*(all (batches bs)).length)
      (times (finalDots H bs V) (volume d L)) G).tensor (K hm)).xs
    let f := g.byRank I pos hb enough small (auxOn B (batches bs) L q room cap) reader
    let p := allocate I (wiresOf B (batches bs) R d) (x,j,embed cap t)
    let input := staged B 0 j cs (PackedBranch.unpack (batches bs) (box (L 2) d) (box (L 1) d))
      (fun h c => ((g.read (K hm) reader I' pos).run h).maps.left c x) data
    Layer.run (raw z.fs) (z.load input) (embed cap t) =
      sumOn cs (fun c => f.maps.left c p * data c) := by
  refine Eq.trans (z.active _ _) ?_
  exact (Body.loadX (I:=I) g pos hb enough small reader q room cap x hx j hj t data).symm

theorem runY (z : Grid hm C b d (sizes B (batches bs)) L P R cap 1 q.atY)
    (x : (config (I/(wiresOf B (batches bs) R d).length) V F).Y)
    (hx : x ∈ schedule _ _ _ (Shape.y ∘ F))
    (j : Tag (batches bs)) (hj : j ∈ tags B (batches bs)) (t : Wire P d)
    (data : (config (I/(wiresOf B (batches bs) R d).length*(all (batches bs)).length)
      (times (finalDots H bs V) (volume d L)) G).Y → K hm) :
    let I' := I/(wiresOf B (batches bs) R d).length
    let cs := ((config (I'*(all (batches bs)).length)
      (times (finalDots H bs V) (volume d L)) G).tensor (K hm)).ys
    let f := g.byRank I pos hb enough small (auxOn B (batches bs) L q room cap) reader
    let p := allocate I (wiresOf B (batches bs) R d) (x,j,embed cap t)
    let input := staged B 1 j cs (PackedBranch.unpack (batches bs) (box (L 0) d) (box (L 2) d))
      (fun h c => ((g.read (K hm) reader I' pos).run h).maps.right c x) data
    Layer.run (raw z.fs) (z.load input) (embed cap t) =
      sumOn cs (fun c => f.maps.right c p * data c) := by
  refine Eq.trans (z.active _ _) ?_
  exact (Body.loadY (I:=I) g pos hb enough small reader q room cap x hx j hj t data).symm

theorem runZ (z : Grid hm C b d (sizes B (batches bs)) L P R cap 2 q.atZ)
    (x : (config (I/(wiresOf B (batches bs) R d).length) V F).Z)
    (hx : x ∈ schedule _ _ _ (Shape.z ∘ F))
    (j : Tag (batches bs)) (hj : j ∈ tags B (batches bs)) (t : Wire P d)
    (data : (config (I/(wiresOf B (batches bs) R d).length*(all (batches bs)).length)
      (times (finalDots H bs V) (volume d L)) G).Z → K hm) :
    let I' := I/(wiresOf B (batches bs) R d).length
    let cs := ((config (I'*(all (batches bs)).length)
      (times (finalDots H bs V) (volume d L)) G).tensor (K hm)).zs
    let f := g.byRank I pos hb enough small (auxOn B (batches bs) L q room cap) reader
    let p := allocate I (wiresOf B (batches bs) R d) (x,j,embed cap t)
    let input := staged B 2 j cs (PackedBranch.unpack (batches bs) (box (L 1) d) (box (L 0) d))
      (fun h c => ((g.read (K hm) reader I' pos).run h).maps.out c x) data
    Layer.run (raw z.fs) (z.load input) (embed cap t) =
      sumOn cs (fun c => f.maps.out c p * data c) := by
  refine Eq.trans (z.active _ _) ?_
  exact (Body.loadZ (I:=I) g pos hb enough small reader q room cap x hx j hj t data).symm

end Physical
end
end ThinMatmul.IntegralAlgebra.BodyColumns
